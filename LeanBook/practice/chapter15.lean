/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 15 章　AI と進める形式化の実際
-- 本書に掲載したコードです．

-- ## 15.2　探す

-- ### Mathlib にあるものを確かめる

import LeanBook.practice.chapter14
set_option linter.missingDocs false

namespace Chapter15

open MeasureTheory ProbabilityTheory

/-- info: @meas_ge_le_variance_div_sq : ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ},
  MemLp X 2 μ → ∀ {c : ℝ}, 0 < c → μ {ω | c ≤ |X ω - ∫ (x : Ω), X x ∂μ|} ≤ ENNReal.ofReal (Var[X; μ] / c ^ 2) -/
#guard_msgs in
#check @meas_ge_le_variance_div_sq
/-- info: @IndepFun.variance_sum : ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type u_2} {X : ι → Ω → ℝ}
  {s : Finset ι},
  (∀ i ∈ s, MemLp (X i) 2 μ) → ((↑s).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) → Var[∑ i ∈ s, X i; μ] = ∑ i ∈ s, Var[X i; μ] -/
#guard_msgs in
#check @IndepFun.variance_sum
/-- info: @variance_const_mul : ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω),
  Var[fun ω ↦ c * X ω; μ] = c ^ 2 * Var[X; μ] -/
#guard_msgs in
#check @variance_const_mul

-- ## 15.5　読み解く

-- ### 公理を確かめる

/-- info: 'Chapter14.weak_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chapter14.weak_law

/-- info: 'Chapter14.weak_law_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chapter14.weak_law_tendsto

-- ## 演習問題

end Chapter15
