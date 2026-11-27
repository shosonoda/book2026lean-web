/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 9 章　数を定義する
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 9.2　自然数

-- ### 定義

import Mathlib
set_option linter.missingDocs false

namespace Chapter09

/-- info: Nat.succ_ne_zero (n : ℕ) : n.succ ≠ 0 -/
#guard_msgs in
#check Nat.succ_ne_zero
/-- info: @Nat.succ.inj : ∀ {m n : ℕ}, m.succ = n.succ → m = n -/
#guard_msgs in
#check @Nat.succ.inj
/-- info: @Nat.rec : {motive : ℕ → Sort u_1} → motive Nat.zero → ((n : ℕ) → motive n → motive n.succ) → (t : ℕ) → motive t -/
#guard_msgs in
#check @Nat.rec

-- ### 足し算の定義

example (n : ℕ) : n + 0 = n :=
  rfl

theorem zero_add' (n : ℕ) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, ih]

-- ### 引き算と割り算

/-- info: 0 -/
#guard_msgs in
#eval (5 : ℕ) - 7
/-- info: 3 -/
#guard_msgs in
#eval (7 : ℕ) / 2

-- ## 9.3　整数

-- ### 定義

/-- info: -3 -/
#guard_msgs in
#eval Int.negSucc 2

-- ### 教科書の構成との対応

example (z : ℤ) : ∃ m n : ℕ, z = m - n := by
  cases z with
  | ofNat k => exact ⟨k, 0, by simp⟩
  | negSucc k => exact ⟨0, k + 1, by simp [Int.negSucc_eq]⟩

example (m n m' n' : ℕ) : (m : ℤ) - n = m' - n' ↔ m + n' = m' + n := by
  omega

-- ### 整数の割り算

/-- info: -4 -/
#guard_msgs in
#eval (-7 : ℤ) / 2
/-- info: 1 -/
#guard_msgs in
#eval (-7 : ℤ) % 2

-- ## 9.4　有理数

-- ### 定義

/-- info: 3 / 2 -/
#guard_msgs in
#eval (6 : ℚ) / 4
/-- info: 3 -/
#guard_msgs in
#eval ((6 : ℚ) / 4).num
/-- info: 2 -/
#guard_msgs in
#eval ((6 : ℚ) / 4).den

-- ### 教科書の構成との対応

example (a b c d : ℚ) (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b :=
  div_eq_div_iff hb hd

-- ### 型による割り算の違い

/-- info: 3 -/
#guard_msgs in
#eval (7 : ℕ) / 2
/-- info: 3 -/
#guard_msgs in
#eval (7 : ℤ) / 2
/-- info: 7 / 2 -/
#guard_msgs in
#eval (7 : ℚ) / 2

-- ## 9.5　実数

-- ### コーシー列から実数を作る

/-- info: Real.mk : CauSeq ℚ abs → ℝ -/
#guard_msgs in
#check @Real.mk
/-- info: @Real.mk_eq : ∀ {f g : CauSeq ℚ abs}, Real.mk f = Real.mk g ↔ f ≈ g -/
#guard_msgs in
#check @Real.mk_eq

-- ### 実数の使い方

/-- info: Real.instField -/
#guard_msgs in
#synth Field ℝ
/-- info: Real.linearOrder -/
#guard_msgs in
#synth LinearOrder ℝ
/-- info: Real.instArchimedean -/
#guard_msgs in
#synth Archimedean ℝ
/-- info: Real.instConditionallyCompleteLinearOrder -/
#guard_msgs in
#synth ConditionallyCompleteLinearOrder ℝ
/-- info: Real.instCompleteSpace -/
#guard_msgs in
#synth CompleteSpace ℝ

-- ## 9.6　実数の完備性

-- ### 上限の存在

/-- info: @Real.exists_isLUB : ∀ {s : Set ℝ}, s.Nonempty → BddAbove s → ∃ x, IsLUB s x -/
#guard_msgs in
#check @Real.exists_isLUB

/-- info: @isLUB_csSup : ∀ {α : Type u_1} [inst : ConditionallyCompleteLattice α] {s : Set α},
  s.Nonempty → autoParam (BddAbove s) isLUB_csSup._auto_1 → IsLUB s (sSup s) -/
#guard_msgs in
#check @isLUB_csSup

/-- info: Real.sSup_empty : sSup ∅ = 0 -/
#guard_msgs in
#check Real.sSup_empty
/-- info: @Real.sSup_of_not_bddAbove : ∀ {s : Set ℝ}, ¬BddAbove s → sSup s = 0 -/
#guard_msgs in
#check @Real.sSup_of_not_bddAbove

-- ### アルキメデス性

example (x : ℝ) : ∃ n : ℕ, x < n :=
  exists_nat_gt x

example (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 1 / (n + 1 : ℝ) < ε :=
  exists_nat_one_div_lt hε

-- ## 9.7　数の型をまたぐ証明

example (m n : ℕ) : ((m + n : ℕ) : ℝ) = (m : ℝ) + n := by
  push_cast
  rfl

example (q : ℚ) : (q : ℝ) ^ 2 = ((q ^ 2 : ℚ) : ℝ) := by
  push_cast
  rfl

example (m n : ℕ) (h : n ≤ m) : ((m - n : ℕ) : ℤ) = (m : ℤ) - n :=
  Nat.cast_sub h

-- ## 9.8　例題：上限の存在を使う

-- ### 主張を書く

/-- 2 乗が 2 以下の，非負の実数の集合． -/
def S : Set ℝ :=
  {x | 0 ≤ x ∧ x ^ 2 ≤ 2}

-- ### 空でないこと

theorem S_nonempty : S.Nonempty := by
  refine ⟨0, ?_⟩
  constructor <;> norm_num

-- ### 上に有界であること

theorem S_bddAbove : BddAbove S := by
  refine ⟨2, ?_⟩
  rintro x ⟨_, hx⟩
  by_contra h
  have hx2 : 2 < x := lt_of_not_ge h
  nlinarith

-- ### 上限の存在と評価

theorem S_isLUB : IsLUB S (sSup S) :=
  isLUB_csSup S_nonempty S_bddAbove

example : 1 ≤ sSup S :=
  le_csSup S_bddAbove ⟨by norm_num, by norm_num⟩

example : sSup S ≤ 2 := by
  apply csSup_le S_nonempty
  rintro x ⟨_, hx⟩
  by_contra h
  have hx2 : 2 < x := lt_of_not_ge h
  nlinarith

-- ## 演習問題

example (m n : ℕ) : (m + 1) + n = (m + n) + 1 := by
  sorry

/-- 1 より小さい実数の集合． -/
def T : Set ℝ :=
  {x | x < 1}

example : T.Nonempty := by
  sorry

example : BddAbove T := by
  sorry

example : sSup T ≤ 1 := by
  sorry

example (m n : ℕ) : ((m * n + 1 : ℕ) : ℝ) = (m : ℝ) * n + 1 := by
  sorry

end Chapter09
