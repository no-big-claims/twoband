import TwoBand.Calibration.BackgroundPrice
import TwoBand.Calibration.PeriodAlphabet

/-!
# Net prices under a change of alphabet

An isomorphism preserves the joint reading and the subtracted background
in every model. The same relation holds for simulated prices. For a period
step this permits the output and the shadow auxiliaries to stay attached
while reindexing between the literal range and the separate fresh digits.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Background

open NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : Y ≃ X}
    {R : Background A} {b : TestPrice K} [Profiles]

/-- Pull back both the observations and the test by the same alphabet
isomorphism. The nominal price and the price paid for the background
are each unchanged in every model. -/
theorem net_pull (hb : b.At v κ) (hR : R.Approx K) (m : Test K A) (hf : B.IsIso A e) :
    (R.pull hf.local).net b (m.pull hf.local) = R.net b m := by
  have he (L : ScaledModel v κ) :
      ((m.pull hf.local).read L ⊔ (R.pull hf.local).read L.series).cost -
        ((R.pull hf.local).read L.series).cost =
      (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost := by
    rw [Test.read_pull]
    unfold pull
    rw [← Read.comap_sup (.of_forall fun _ => hf.local),
      Read.cost_comap (.of_forall fun _ => hf),
      Read.cost_comap (.of_forall fun _ => hf)]
  have hs := hR.pull hf.local
  apply le_antisymm
  · simpa only [add_zero] using transfer hb hs hR (m := m.pull hf.local)
      (n := m) (D := 0) (E := 0) (fun L => (congrArg (· + _) (he L)).le)
  · simpa only [add_zero] using transfer hb hR hs (m := m)
      (n := m.pull hf.local) (D := 0) (E := 0) (fun L => (congrArg (· + _) (he L).symm).le)

omit [Profiles] [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
private theorem test_inverse (hf : B.IsIso A e) (m : Test K A) :
    (m.pull hf.local).pull hf.symm.local = m := by
  induction m using Test.induct2 with
  | zero => rw [map_zero, map_zero]
  | tap => simp [Test.tap, Test.pull_run, Tap.pull, Function.comp_def]
  | win => simp [Test.win, Test.pull_run, Win.pull, Function.comp_def]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

variable {U : Type} [Finite U] [Nonempty U] {E : Env U}
    {F : Type} [Fintype F] {Q : F → Row K X A}
    {w : FinPlace K} {α T M : ℝ} (hp : Presents Q) (hg : ∀ r, (Q r).Good w α T M)

omit [Profiles] [Finite U] [Nonempty U] [Finite X] [Nonempty X] in
theorem pull_literal_prod (H : ℝ) :
    ((literalTests hp hg H).pull (Env.local_fst (B := E))).pull
      (values_prod_iso hp hg E).local =
      (afterStep Q H).pull Env.local_fst := by
  rw [← pull_literalTests hp hg]
  generalize literalTests hp hg H = m
  induction m using Test.induct2 with
  | zero => simp
  | tap => simp only [Test.tap, Test.pull_run, Cmd.pull]; rfl
  | win => simp only [Test.win, Test.pull_run, Cmd.pull]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Work on the separate factors for an arbitrary literal packet test and
a shadow background. Both have access to the same auxiliary variables. -/
theorem net_literal_prod (hb : b.At v κ)
    {D : Background ((literal hp hg).prod E)} (hD : D.Approx K)
    (t : Test K ((literal hp hg).prod E)) :
    (D.pull (values_prod_iso hp hg E).local).net b
        ((afterStep Q T).pull Env.local_fst + t.pull (values_prod_iso hp hg E).local) =
      D.net b ((literalTests hp hg T).pull Env.local_fst + t) := by
  rw [← pull_literal_prod hp hg, ← map_add]
  exact net_pull hb hD _ (values_prod_iso hp hg E)

/-- Reindex the post-step test and shadow background by literal coordinates.
This direction preserves the enlarged marker list for the following step. -/
theorem net_enlarged_prod (hb : b.At v κ)
    {D : Background ((A.prod (tags Q)).prod E)} (hD : D.Approx K)
    (t : Test K ((A.prod (tags Q)).prod E)) :
    (D.pull (values_prod_iso hp hg E).symm.local).net b
        ((literalTests hp hg T).pull Env.local_fst +
          t.pull (values_prod_iso hp hg E).symm.local) =
      D.net b ((afterStep Q T).pull Env.local_fst + t) := by
  have he := values_prod_iso hp hg E
  have h := net_pull hb hD ((afterStep Q T).pull Env.local_fst + t) he.symm
  rw [map_add, ← pull_literal_prod hp hg, test_inverse he, pull_literal_prod hp hg] at h
  exact h

theorem net_literal (hb : b.At v κ)
    {D : Background (literal hp hg)} (hD : D.Approx K) (t : Test K (literal hp hg)) :
    (D.pull (values_iso hp hg).local).net b (afterStep Q T + t.pull (values_iso hp hg).local) =
      D.net b (literalTests hp hg T + t) := by
  rw [← pull_literalTests hp hg, ← map_add]
  exact net_pull hb hD _ (values_iso hp hg)

theorem net_enlarged (hb : b.At v κ)
    {D : Background (A.prod (tags Q))} (hD : D.Approx K) (t : Test K (A.prod (tags Q))) :
    (D.pull (values_iso hp hg).symm.local).net b
        (literalTests hp hg T + t.pull (values_iso hp hg).symm.local) =
      D.net b (afterStep Q T + t) := by
  have he := values_iso hp hg
  have h := net_pull hb hD (afterStep Q T + t) he.symm
  rw [map_add, ← pull_literalTests hp hg, test_inverse he, pull_literalTests hp hg] at h
  exact h

end TwoBand.Calibration.Period.Background
