/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』付録 B　Mathlib に何があるかを調べる
-- 本書に掲載したコードです．

-- ## B.3　名前から場所を調べる

-- ### コマンドで調べる

import Mathlib
set_option linter.missingDocs false

open Lean Elab Command in
/-- 名前が定義されているモジュールを表示する． -/
elab "#where_is " ids:ident+ : command => do
  let env ← getEnv
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    match env.getModuleFor? n with
    | some m => logInfo m!"{n}: {m}"
    | none => logInfo m!"{n}: このファイルで定義されている"

/-- info: Real.sqrt: Mathlib.Analysis.Real.Sqrt -/
#guard_msgs in
#where_is Real.sqrt
/-- info: ProbabilityTheory.variance: Mathlib.Probability.Moments.Variance -/
#guard_msgs in
#where_is ProbabilityTheory.variance
/-- info: MeasureTheory.integral: Mathlib.MeasureTheory.Integral.Bochner.Basic -/
#guard_msgs in
#where_is MeasureTheory.integral

-- ### 定義の中身を見る

/-- info: def Irrational : ℝ → Prop :=
fun x ↦ x ∉ Set.range Rat.cast -/
#guard_msgs in
#print Irrational
/-- info: irrational_sqrt_two : Irrational √2 -/
#guard_msgs in
#check @irrational_sqrt_two
