/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 13 章　演習問題の解答

第 13 章「代数」の演習問題の解答例です．

**演習 13.1**　3 の倍数の和，0，3 の倍数の符号を変えたものが，どれも 3 の倍数であることを示します．
-/
import LeanBook.practice.chapter13

namespace Chapter13.Answers

/-- 3 の倍数の全体． -/
def threes : AddSubgroup ℤ where
  carrier := {n | 3 ∣ n}
  add_mem' := by
    intro a b ha hb
    exact dvd_add ha hb
  zero_mem' := dvd_zero 3
  neg_mem' := by
    intro a ha
    exact dvd_neg.mpr ha

/-
**演習 13.2**　`map_zero'` は $3 \cdot 0 = 0$，`map_add'` は $3(a + b) = 3a + 3b$ です．
-/

/-- 3 倍する写像． -/
def triple : ℤ →+ ℤ where
  toFun := fun n => 3 * n
  map_zero' := by simp
  map_add' := by
    intro a b
    ring

/-
像の要素は，ある `k` について `3 * k` と書ける整数です．
`threes` の要素は，3 で割り切れる整数，すなわち，ある `k` について `3 * k` に等しい整数です．
どちらも同じ `k` が証拠になります．
-/

example : triple.range = threes := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-
**演習 13.3**　$3 \cdot 5 = 15 = 2 \cdot 7 + 1$，$2^3 = 8 = 7 + 1$ です．
`ZMod 7` は有限なので，等式は `decide` で判定できます．
-/

example : (3 : ZMod 7) * 5 = 1 := by
  decide

example : (2 : ZMod 7) ^ 3 = 1 := by
  decide

/-
**演習 13.4**　演習 4.3 と同じく，`map_inv` を使います．
-/

example {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ :=
  map_inv f a

/-
**演習 13.5**　$\mathbb{Z} / 5\mathbb{Z}$ と `ZMod 5` の同型を使って，要素の個数を `ZMod 5` の要素の個数に直します．
-/

example : Nat.card (ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) = 5 := by
  have e : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ) ≃+ ZMod 5 :=
    Int.quotientZMultiplesNatEquivZMod 5
  rw [Nat.card_congr e.toEquiv]
  simp

/-
**演習 13.6**　交換法則は，4 通りの組み合わせをすべて確かめれば示せます．
-/

instance : CommGroup Sign :=
  { (inferInstance : Group Sign) with
    mul_comm := by
      intro a b
      cases a <;> cases b <;> rfl }

example (a b : Sign) : a * b = b * a :=
  mul_comm a b

end Chapter13.Answers
