/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 13 章　代数
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 13.2　群を定義する

-- ### 群であることを示す

import Mathlib
set_option linter.missingDocs false

namespace Chapter13

/-- 符号． -/
inductive Sign where
  | pos
  | neg
  deriving DecidableEq

/-- 符号の掛け算． -/
def Sign.mul : Sign → Sign → Sign
  | pos, s => s
  | neg, pos => neg
  | neg, neg => pos

instance : Group Sign where
  mul := Sign.mul
  one := Sign.pos
  inv := id
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  one_mul := by
    intro a
    cases a <;> rfl
  mul_one := by
    intro a
    cases a <;> rfl
  inv_mul_cancel := by
    intro a
    cases a <;> rfl

-- ### 一般的な定理が使えるようになる

example : Sign.neg * Sign.neg = 1 :=
  rfl

example (a b : Sign) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

-- ## 13.3　部分群と準同型

-- ### 部分群を定義する

/-- 偶数の全体． -/
def evens : AddSubgroup ℤ where
  carrier := {n | Even n}
  add_mem' := fun ha hb => Even.add ha hb
  zero_mem' := Even.zero
  neg_mem' := fun ha => Even.neg ha

example : (4 : ℤ) ∈ evens := by
  change Even (4 : ℤ)
  decide

-- ### 準同型を定義する

/-- 2 倍する写像． -/
def double : ℤ →+ ℤ where
  toFun := fun n => 2 * n
  map_zero' := by simp
  map_add' := by
    intro a b
    ring

-- ### 核と像

example (n : ℤ) : n ∈ double.ker ↔ n = 0 := by
  rw [AddMonoidHom.mem_ker]
  change 2 * n = 0 ↔ n = 0
  omega

example : double.range = evens := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩
    change Even (2 * k)
    exact even_two_mul k
  · intro hn
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by change 2 * k = n; omega⟩

-- ## 13.4　Mathlib の定理を読む

-- ### Lagrange の定理

/-- info: @Subgroup.card_subgroup_dvd_card : ∀ {α : Type u_1} [inst : Group α] (s : Subgroup α), Nat.card ↥s ∣ Nat.card α -/
#guard_msgs in
#check @Subgroup.card_subgroup_dvd_card

-- ### 準同型定理

/-- info: @QuotientGroup.quotientKerEquivRange : {G : Type u_1} →
  [inst : Group G] → {H : Type u_2} → [inst_1 : Group H] → (φ : G →* H) → G ⧸ φ.ker ≃* ↥φ.range -/
#guard_msgs in
#check @QuotientGroup.quotientKerEquivRange

-- ### Fermat の小定理

example : (7 : ZMod 5) = 2 := by
  decide

example : (3 : ZMod 5) * 2 = 1 := by
  decide

/-- info: @ZMod.pow_card_sub_one_eq_one : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {a : ZMod p}, a ≠ 0 → a ^ (p - 1) = 1 -/
#guard_msgs in
#check @ZMod.pow_card_sub_one_eq_one

example (a : ZMod 7) (ha : a ≠ 0) : a ^ 6 = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ZMod.pow_card_sub_one_eq_one ha

-- ## 13.5　例題：偶数のなす部分群による商

-- ### 補題を探す

/-- info: Int.quotientZMultiplesNatEquivZMod : (n : ℕ) → ℤ ⧸ AddSubgroup.zmultiples ↑n ≃+ ZMod n -/
#guard_msgs in
#check @Int.quotientZMultiplesNatEquivZMod

/-- info: @Int.mem_zmultiples_iff : ∀ {a b : ℤ}, b ∈ AddSubgroup.zmultiples a ↔ a ∣ b -/
#guard_msgs in
#check @Int.mem_zmultiples_iff
/-- info: @even_iff_two_dvd : ∀ {α : Type u_1} [inst : Semiring α] {a : α}, Even a ↔ 2 ∣ a -/
#guard_msgs in
#check @even_iff_two_dvd

-- ### 証明を書く

theorem evens_eq : evens = AddSubgroup.zmultiples (2 : ℤ) := by
  ext n
  change Even n ↔ n ∈ AddSubgroup.zmultiples (2 : ℤ)
  rw [Int.mem_zmultiples_iff, even_iff_two_dvd]

theorem card_quotient_evens : Nat.card (ℤ ⧸ evens) = 2 := by
  rw [evens_eq]
  have e : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ) ≃+ ZMod 2 :=
    Int.quotientZMultiplesNatEquivZMod 2
  rw [Nat.card_congr e.toEquiv]
  simp

-- ## 演習問題

/-- 3 の倍数の全体． -/
def threes : AddSubgroup ℤ where
  carrier := {n | 3 ∣ n}
  add_mem' := sorry
  zero_mem' := sorry
  neg_mem' := sorry

/-- 3 倍する写像． -/
def triple : ℤ →+ ℤ where
  toFun := fun n => 3 * n
  map_zero' := sorry
  map_add' := sorry

example : triple.range = threes := by
  sorry

example : (3 : ZMod 7) * 5 = 1 := by
  sorry

example : (2 : ZMod 7) ^ 3 = 1 := by
  sorry

example {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  sorry

example : Nat.card (ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) = 5 := by
  sorry

end Chapter13
