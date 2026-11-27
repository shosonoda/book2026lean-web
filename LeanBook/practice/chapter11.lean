/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 11 章　微分積分
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 11.1　対応表

import Mathlib
set_option linter.missingDocs false

namespace Chapter11

open Filter Topology Real

-- ## 11.2　数列と級数

-- ### はさみうちの原理

/-- info: @squeeze_zero_norm : ∀ {α : Type u_1} {E : Type u_2} [inst : SeminormedAddGroup E] {f : α → E} {a : α → ℝ}
  {t₀ : Filter α}, (∀ (n : α), ‖f n‖ ≤ a n) → Tendsto a t₀ (𝓝 0) → Tendsto f t₀ (𝓝 0) -/
#guard_msgs in
#check @squeeze_zero_norm

example : Tendsto (fun n : ℕ => sin n / n) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => 1 / (n : ℝ))
  · intro n
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr
    exact abs_sin_le_one n
  · exact tendsto_one_div_atTop_nhds_zero_nat

-- ### 級数の和

/-- info: @hasSum_geometric_of_lt_one : ∀ {r : ℝ}, 0 ≤ r → r < 1 → HasSum (fun n ↦ r ^ n) (1 - r)⁻¹ -/
#guard_msgs in
#check @hasSum_geometric_of_lt_one

example : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  have h := hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

-- ## 11.3　連続関数の定理

-- ### 集合の上での連続性

example (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) : ContinuousOn f (Set.Icc a b) :=
  hf.continuousOn

-- ### 中間値の定理

/-- info: @intermediate_value_Icc : ∀ {α : Type u_1} [inst : TopologicalSpace α] [inst_1 : ConditionallyCompleteLinearOrder α]
  [OrderTopology α] [DenselyOrdered α] {δ : Type u_2} [inst_4 : LinearOrder δ] [inst_5 : TopologicalSpace δ]
  [OrderClosedTopology δ] {a b : α},
  a ≤ b → ∀ {f : α → δ}, ContinuousOn f (Set.Icc a b) → Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b -/
#guard_msgs in
#check @intermediate_value_Icc

example : ∃ x ∈ Set.Icc (1 : ℝ) 2, x ^ 2 = 2 := by
  have hf : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc 1 2) := by fun_prop
  have h := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf
  have h2 : (2 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 2) (2 ^ 2) := by
    constructor <;> norm_num
  obtain ⟨x, hx, hx2⟩ := h h2
  exact ⟨x, hx, hx2⟩

-- ### 最大値の定理

/-- info: @IsCompact.exists_isMaxOn : ∀ {α : Type u_1} {β : Type u_2} [inst : LinearOrder α] [inst_1 : TopologicalSpace α]
  [inst_2 : TopologicalSpace β] [ClosedIciTopology α] {s : Set β},
  IsCompact s → s.Nonempty → ∀ {f : β → α}, ContinuousOn f s → ∃ x ∈ s, IsMaxOn f s x -/
#guard_msgs in
#check @IsCompact.exists_isMaxOn

example (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x := by
  obtain ⟨x, hx, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf.continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

-- ## 11.4　微分

-- ### 定義

/-- info: @hasDerivAt_iff_tendsto_slope : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {F : Type u_2}
  [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {x : 𝕜},
  HasDerivAt f f' x ↔ Tendsto (slope f x) (𝓝[≠] x) (𝓝 f') -/
#guard_msgs in
#check @hasDerivAt_iff_tendsto_slope

-- ### 計算規則

/-- info: @HasDerivAt.add : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {F : Type u_2} [inst_1 : NormedAddCommGroup F]
  [inst_2 : NormedSpace 𝕜 F] {f g : 𝕜 → F} {f' g' : F} {x : 𝕜},
  HasDerivAt f f' x → HasDerivAt g g' x → HasDerivAt (f + g) (f' + g') x -/
#guard_msgs in
#check @HasDerivAt.add
/-- info: @HasDerivAt.mul : ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {x : 𝕜} {𝔸 : Type u_2} [inst_1 : NormedRing 𝔸]
  [inst_2 : NormedAlgebra 𝕜 𝔸] {c d : 𝕜 → 𝔸} {c' d' : 𝔸},
  HasDerivAt c c' x → HasDerivAt d d' x → HasDerivAt (c * d) (c' * d x + c x * d') x -/
#guard_msgs in
#check @HasDerivAt.mul

example (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 * sin x) (2 * x * sin x + x ^ 2 * cos x) x := by
  have h₁ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h₂ : HasDerivAt sin (cos x) x := Real.hasDerivAt_sin x
  exact h₁.mul h₂

example (x : ℝ) : deriv (fun x : ℝ => x ^ 2) x = 2 * x := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  exact h.deriv

-- ### 便宜上の値としての `deriv`

example : deriv (fun x : ℝ => |x|) 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  exact not_differentiableAt_abs_zero

-- ## 11.5　平均値の定理

/-- info: @exists_deriv_eq_zero : ∀ {f : ℝ → ℝ} {a b : ℝ},
  a < b → ContinuousOn f (Set.Icc a b) → f a = f b → ∃ c ∈ Set.Ioo a b, deriv f c = 0 -/
#guard_msgs in
#check @exists_deriv_eq_zero
/-- info: exists_deriv_eq_slope : ∀ (f : ℝ → ℝ) {a b : ℝ},
  a < b →
    ContinuousOn f (Set.Icc a b) →
      DifferentiableOn ℝ f (Set.Ioo a b) → ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) -/
#guard_msgs in
#check @exists_deriv_eq_slope

example (f : ℝ → ℝ) (hf : Differentiable ℝ f) (h : ∀ x, deriv f x = 0) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero hf h x y

-- ## 11.6　積分

-- ### 可積分性

/-- info: @intervalIntegral.integral_add : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {a b : ℝ}
  {f g : ℝ → E} {μ : MeasureTheory.Measure ℝ},
  IntervalIntegrable f μ a b →
    IntervalIntegrable g μ a b → ∫ (x : ℝ) in a..b, f x + g x ∂μ = ∫ (x : ℝ) in a..b, f x ∂μ + ∫ (x : ℝ) in a..b, g x ∂μ -/
#guard_msgs in
#check @intervalIntegral.integral_add

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

-- ### 微分積分学の基本定理

example (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    deriv (fun u => ∫ x in a..u, f x) b = f b :=
  Continuous.deriv_integral f hf a b

/-- info: @intervalIntegral.integral_eq_sub_of_hasDerivAt : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {a b : ℝ} [CompleteSpace E] {f f' : ℝ → E},
  (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) →
    IntervalIntegrable f' MeasureTheory.volume a b → ∫ (y : ℝ) in a..b, f' y = f b - f a -/
#guard_msgs in
#check @intervalIntegral.integral_eq_sub_of_hasDerivAt

example : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => x ^ 2) (2 * x) x := by
    intro x _
    simpa using hasDerivAt_pow 2 x
  have hint : IntervalIntegrable (fun x : ℝ => 2 * x) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hint]
  norm_num

-- ## 11.7　例題

-- ### 例題 1：方程式の解の存在

theorem exists_root : ∃ x ∈ Set.Icc (0 : ℝ) 1, x ^ 3 + x - 1 = 0 := by
  have hf : ContinuousOn (fun x : ℝ => x ^ 3 + x - 1) (Set.Icc 0 1) := by fun_prop
  have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf
  have h0 : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3 + 0 - 1) (1 ^ 3 + 1 - 1) := by
    constructor <;> norm_num
  obtain ⟨x, hx, hx0⟩ := h h0
  exact ⟨x, hx, hx0⟩

-- ### 例題 2：導関数が有界な関数

theorem abs_sub_le_of_deriv_le (f : ℝ → ℝ) (hf : Differentiable ℝ f) (M : ℝ)
    (hM : ∀ x, |deriv f x| ≤ M) (a b : ℝ) (hab : a < b) :
    |f b - f a| ≤ M * (b - a) := by
  obtain ⟨c, _, hc⟩ :=
    exists_deriv_eq_slope f hab hf.continuous.continuousOn hf.differentiableOn
  have hba : 0 < b - a := by linarith
  have h : f b - f a = deriv f c * (b - a) := by
    rw [hc]
    field_simp
  rw [h, abs_mul, abs_of_pos hba]
  exact mul_le_mul_of_nonneg_right (hM c) hba.le

-- ## 演習問題

example : Tendsto (fun n : ℕ => cos n / n) atTop (𝓝 0) := by
  sorry

example : HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ n) (3 / 2) := by
  sorry

example : ∃ x ∈ Set.Icc (0 : ℝ) 1, x ^ 5 + x = 1 := by
  sorry

example (x : ℝ) : HasDerivAt (fun x : ℝ => x * exp x) (exp x + x * exp x) x := by
  sorry

example : ∫ x in (0 : ℝ)..2, 3 * x ^ 2 = 8 := by
  sorry

example (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 = f 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, deriv f c = 0 := by
  sorry

example (a b : ℝ) (hab : a < b) : |sin b - sin a| ≤ b - a := by
  sorry

end Chapter11
