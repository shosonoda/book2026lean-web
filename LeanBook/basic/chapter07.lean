/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 7 章　生成 AI と進める形式化
-- 本書に掲載したコードです．

-- ## 7.3　定理の主張を読む

import Mathlib
set_option linter.missingDocs false

namespace Chapter07

-- ### 名前と説明文を信用しない

/-- リーマン予想． -/
theorem riemann_hypothesis : 1 + 1 = 2 :=
  rfl

-- ### 定義を読む

/-- 関数 `f` は有界である． -/
def IsBounded (f : ℝ → ℝ) : Prop :=
  ∃ M, ∀ x, f x ≤ M

/-- 有界な関数の和は有界である． -/
theorem isBounded_add {f g : ℝ → ℝ} (hf : IsBounded f) (hg : IsBounded g) :
    IsBounded (fun x => f x + g x) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, fun x => add_le_add (hM x) (hN x)⟩

example : IsBounded (fun x => -x ^ 2) :=
  ⟨0, fun x => neg_nonpos.mpr (sq_nonneg x)⟩

-- ### 量化子の順序を読む

/-- `f` はすべての点で連続である． -/
def ContinuousEverywhere (f : ℝ → ℝ) : Prop :=
  ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x| < ε

/-- `f` は一様連続である． -/
def UniformlyContinuous' (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, ∀ y, |y - x| < δ → |f y - f x| < ε

-- ### 仮定が満たされうるかを確かめる

theorem vacuous (f : ℝ → ℝ) (h : ∀ x, f x < f x) : ∀ x, f x = 0 := by
  intro x
  exact absurd (h x) (lt_irrefl _)

-- ## 7.4　証明を検証する

-- ### 第 2 段階：公理の確認

/-- info: 'Chapter07.isBounded_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isBounded_add

-- ## 演習問題

/-- 数列 `s` は収束する． -/
def Converges (s : ℕ → ℝ) : Prop :=
  ∃ a, ∀ ε > 0, ∃ N, |s N - a| < ε

/-- 定数列は収束する． -/
theorem converges_const (c : ℝ) : Converges (fun _ => c) :=
  ⟨c, fun ε hε => ⟨0, by simpa using hε⟩⟩

theorem strange (x : ℝ) (h₁ : x ^ 2 < 0) : x = 1 := by
  nlinarith [sq_nonneg x]

end Chapter07
