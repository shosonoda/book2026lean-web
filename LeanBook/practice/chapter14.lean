/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 14 章　確率
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 14.1　対応表

import Mathlib
set_option linter.missingDocs false

namespace Chapter14

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- ## 14.2　確率空間

-- ### 確率空間の書き方

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- ### 事象と確率

example [IsProbabilityMeasure P] : P Set.univ = 1 :=
  measure_univ

example [IsProbabilityMeasure P] (A : Set Ω) : P A ≤ 1 :=
  prob_le_one

example (A B : Set Ω) (h : A ⊆ B) : P A ≤ P B :=
  measure_mono h

example (A B : Set Ω) : P (A ∪ B) ≤ P A + P B :=
  measure_union_le A B

example [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A) :
    P Aᶜ = 1 - P A :=
  prob_compl_eq_one_sub hA

-- ## 14.3　期待値と分散

-- ### 期待値は積分である

example (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P) :
    P[X + Y] = P[X] + P[Y] :=
  integral_add hX hY

example (X : Ω → ℝ) (c : ℝ) : P[fun ω => c * X ω] = c * P[X] :=
  integral_const_mul c X

example [IsProbabilityMeasure P] (c : ℝ) : P[fun _ : Ω => c] = c := by
  simp

-- ### 分散

example (X : Ω → ℝ) (hX : AEMeasurable X P) :
    Var[X; P] = ∫ ω, (X ω - P[X]) ^ 2 ∂P :=
  variance_eq_integral hX

example [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P) :
    Var[X; P] = P[X ^ 2] - P[X] ^ 2 :=
  variance_eq_sub hX

example (X : Ω → ℝ) : 0 ≤ Var[X; P] :=
  variance_nonneg X P

example [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P) : Integrable X P :=
  hX.integrable one_le_two

-- ## 14.4　Chebyshev の不等式

/-- info: @meas_ge_le_variance_div_sq : ∀ {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ},
  MemLp X 2 μ → ∀ {c : ℝ}, 0 < c → μ {ω | c ≤ |X ω - ∫ (x : Ω), X x ∂μ|} ≤ ENNReal.ofReal (Var[X; μ] / c ^ 2) -/
#guard_msgs in
#check @meas_ge_le_variance_div_sq

example [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P) (c : ℝ) (hc : 0 < c) :
    P {ω | c ≤ |X ω - P[X]|} ≤ ENNReal.ofReal (Var[X; P] / c ^ 2) :=
  meas_ge_le_variance_div_sq hX hc

-- ## 14.5　独立性

-- ### 定義

/-- info: @indepFun_iff_measure_inter_preimage_eq_mul : ∀ {Ω : Type u_2} {β : Type u_3} {β' : Type u_4} {_mΩ : MeasurableSpace Ω}
  {μ : Measure Ω} {f : Ω → β} {g : Ω → β'} {mβ : MeasurableSpace β} {mβ' : MeasurableSpace β'},
  f ⟂ᵢ[μ] g ↔
    ∀ (s : Set β) (t : Set β'), MeasurableSet s → MeasurableSet t → μ (f ⁻¹' s ∩ g ⁻¹' t) = μ (f ⁻¹' s) * μ (g ⁻¹' t) -/
#guard_msgs in
#check @indepFun_iff_measure_inter_preimage_eq_mul

-- ### 独立な確率変数の和の分散

/-- info: @IndepFun.variance_add : ∀ {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ},
  MemLp X 2 μ → MemLp Y 2 μ → X ⟂ᵢ[μ] Y → Var[X + Y; μ] = Var[X; μ] + Var[Y; μ] -/
#guard_msgs in
#check @IndepFun.variance_add

-- ## 14.6　例題：大数の弱法則

-- ### 定義と仮定を書く

/-- 標本平均． -/
noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω

variable {X : ℕ → Ω → ℝ} {m v : ℝ}

-- ### 補題 1：標本平均は 2 乗可積分である

theorem memLp_sampleMean (hX : ∀ i, MemLp (X i) 2 P) (n : ℕ) :
    MemLp (sampleMean X n) 2 P :=
  (memLp_finsetSum _ fun i _ => hX i).const_mul _

-- ### 補題 2：標本平均の期待値

theorem integral_sampleMean [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hm : ∀ i, P[X i] = m) {n : ℕ} (hn : 0 < n) : P[sampleMean X n] = m := by
  have hint : ∀ i ∈ Finset.range n, Integrable (X i) P :=
    fun i _ => (hX i).integrable one_le_two
  unfold sampleMean
  rw [integral_const_mul, integral_finsetSum _ hint]
  simp only [hm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

-- ### 補題 3：標本平均の分散

theorem variance_sampleMean (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j => X i ⟂ᵢ[P] X j) (hv : ∀ i, Var[X i; P] = v)
    {n : ℕ} (hn : 0 < n) : Var[sampleMean X n; P] = v / n := by
  have hsum : Var[∑ i ∈ Finset.range n, X i; P] = ∑ i ∈ Finset.range n, Var[X i; P] :=
    IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hindep hij)
  have hfun : sampleMean X n = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i) ω := by
    funext ω
    simp [sampleMean]
  rw [hfun, variance_const_mul, hsum]
  simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

-- ### 定理：大数の弱法則

theorem weak_law [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] = v)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |sampleMean X n ω - m|} ≤ ENNReal.ofReal (v / (n * ε ^ 2)) := by
  have h := meas_ge_le_variance_div_sq (memLp_sampleMean hX n) hε
  rw [integral_sampleMean hX hm hn, variance_sampleMean hX hindep hv hn] at h
  rwa [div_div] at h

-- ### 系：確率が 0 に収束する

theorem weak_law_tendsto [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] = v)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => P {ω | ε ≤ |sampleMean X n ω - m|})
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (v / (n * ε ^ 2)))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    have heq : (fun n : ℕ => v / (n * ε ^ 2)) = fun n : ℕ => (v / ε ^ 2) * (1 / (n : ℝ)) := by
      funext n
      field_simp
    rw [heq]
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (v / ε ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun n => zero_le
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact weak_law hX hindep hm hv hn hε

-- ### 大数の強法則

/-- info: @strong_law_ae : ∀ {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : Type u_3} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [CompleteSpace E] [inst_3 : MeasurableSpace E] [BorelSpace E] (X : ℕ → Ω → E),
  Integrable (X 0) μ →
    Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[μ] x2) X) →
      (∀ (i : ℕ), IdentDistrib (X i) (X 0) μ μ) →
        ∀ᵐ (ω : Ω) ∂μ,
          Filter.Tendsto (fun n ↦ (↑n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) Filter.atTop (nhds (∫ (x : Ω), X 0 x ∂μ)) -/
#guard_msgs in
#check @strong_law_ae

-- ## 演習問題

example (A B : Set Ω) : P (A ∩ B) ≤ P A := by
  sorry

example (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P) :
    P[fun ω => 2 * X ω + 3 * Y ω] = 2 * P[X] + 3 * P[Y] := by
  sorry

example [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P)
    (hm : P[X] = 0) (hv : Var[X; P] = 1) :
    P {ω | 2 ≤ |X ω|} ≤ ENNReal.ofReal (1 / 4) := by
  sorry

example [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P)
    (hindep : Pairwise fun i j => X i ⟂ᵢ[P] X j)
    (hm : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] = 1) :
    P {ω | 1 ≤ |sampleMean X 100 ω - m|} ≤ ENNReal.ofReal (1 / 100) := by
  sorry

end Chapter14
