import TwoBand.Calibration.PeriodDigits
import TwoBand.Calibration.Representative

/-!
# Digits with a fixed coprime correction

A multiplier for a singleton may divide pN with N prime to p. The old
markers still lose only log p at the selected place. Every fresh lift
is itself a multiple of N, so a run with product ±pN can be divided
exactly by N on completion. This last assertion is algebraic; comparing
the normalized and unnormalized reading costs is a separate step.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration

open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith

namespace Period
section
variable {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)} {p N : ℕ}

/-- An integral lift of the digit after undoing N in the residue ring. -/
def unscaledDigitRep (p N : ℕ) (d : 𝓞 K ⧸ I) : 𝓞 K :=
  digitRep p ((N.gcdA p : 𝓞 K ⧸ I) * d)

def scaledDigitRep (p N : ℕ) (d : 𝓞 K ⧸ I) : 𝓞 K :=
  N * unscaledDigitRep p N d

theorem scaledDigitRep_dvd (p N : ℕ) (d : 𝓞 K ⧸ I) : (N : 𝓞 K) ∣ scaledDigitRep p N d :=
  dvd_mul_right _ _

theorem scaledDigitRep_mk (hp : (p : 𝓞 K) ∈ I) (hN : Nat.Coprime N p)
    (d : 𝓞 K ⧸ I) : Ideal.Quotient.mk I (scaledDigitRep p N d) = d := by
  have hz : (p : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hb := congrArg (fun z : ℤ => (z : 𝓞 K ⧸ I)) (Nat.gcd_eq_gcd_ab N p)
  simp only [hN.gcd_eq_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one, Int.cast_one,
    hz, zero_mul, add_zero] at hb
  rw [scaledDigitRep,unscaledDigitRep,map_mul,map_natCast,digitRep_mk p hp,
    ← mul_assoc,← hb,one_mul]

theorem unscaledDigitRep_bound (hp : 0 < p) (N : ℕ) (d : 𝓞 K ⧸ I) (σ : K →+* ℂ) :
    ‖σ (unscaledDigitRep p N d : K)‖ ≤ digitConstant K * p := digitRep_bound hp _ σ

theorem scaledDigitRep_bound (hp : 0 < p) (N : ℕ) (d : 𝓞 K ⧸ I) (σ : K →+* ℂ) :
    ‖σ (scaledDigitRep p N d : K)‖ ≤ N * (digitConstant K * p) := by
  rw [scaledDigitRep,RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,map_mul,
    map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (unscaledDigitRep_bound hp N d σ) (Nat.cast_nonneg _)

theorem scaledDigitRep_log (hp : 0 < p) (hN : 0 < N) (d : 𝓞 K ⧸ I) (σ : K →+* ℂ) :
    log (max 1 ‖σ (scaledDigitRep p N d : K)‖) ≤
      log (N : ℝ) + (log (digitConstant K) + log (p : ℝ)) := by
  have hC := one_le_digitConstant K
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC' := one_le_mul_of_one_le_of_one_le hC hp'
  rw [← log_mul (zero_lt_one.trans_le hC).ne' (zero_lt_one.trans_le hp').ne',
    ← log_mul (zero_lt_one.trans_le hN').ne' (zero_lt_one.trans_le hC').ne']
  exact log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (one_le_mul_of_one_le_of_one_le hN' hC') (scaledDigitRep_bound hp N d σ))

end

section
variable {R : Type*} [CommRing R]

/-- Instructions in order, pairing each multiplier with its unscaled
digit. Inactive instructions may be represented by the pair (1,0). -/
def correctedFold (N : ℕ) (z : R) (xs : List (R × R)) : R :=
  xs.foldl (fun x a => a.1 * x + N * a.2) z

theorem correctedFold_eq (N : ℕ) (z : R) (xs : List (R × R)) :
    correctedFold N z xs =
      (xs.map Prod.fst).prod * z + (N : R) * correctedFold 1 0 xs := by
  unfold correctedFold
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.prod_append,List.map_singleton,List.prod_singleton]
    rw [ih,Nat.cast_one]
    ring

theorem correctedFold_normalize {N : ℕ} (z : R) (xs : List (R × R)) {a : R}
    (hprod : (xs.map Prod.fst).prod = (N : R) * a) :
    correctedFold N z xs = (N : R) * (a * z + correctedFold 1 0 xs) := by
  rw [correctedFold_eq,hprod,mul_add,mul_assoc]

/-- The same normalized noise works for every initial coordinate. -/
theorem correctedFold_signed {N p : ℕ} (xs : List (R × R)) {a : ℤ}
    (ha : a.natAbs = p) (hprod : (xs.map Prod.fst).prod = (N : R) * (a : R)) :
    ((a : R) = p ∨ (a : R) = -(p : R)) ∧
      ∀ z, correctedFold N z xs = (N : R) * ((a : R) * z + correctedFold 1 0 xs) := by
  refine ⟨?_,fun z => correctedFold_normalize z xs hprod⟩
  rcases Int.natAbs_eq_iff.mp ha with h|h
  · exact .inl (by rw [h,Int.cast_natCast])
  · exact .inr (by rw [h,Int.cast_neg,Int.cast_natCast])

end

section
variable {K : Type*} [Field K] [NumberField K]

/-- Division in the ambient number field recovers an integral result. -/
theorem correctedFold_div {N : ℕ} (hN : 0 < N) (z : 𝓞 K) (xs : List (𝓞 K × 𝓞 K))
    {a : 𝓞 K} (hprod : (xs.map Prod.fst).prod = (N : 𝓞 K) * a) :
    (correctedFold (R := 𝓞 K) N z xs : K) / N = ((a * z + correctedFold 1 0 xs : 𝓞 K) : K) := by
  rw [correctedFold_normalize z xs hprod,RingOfIntegers.coe_eq_algebraMap,map_mul,map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- A run can use different residue ideals for each instruction.
The same correction can be removed from every digit simultaneously. -/
theorem correctedFold_digits {N : ℕ} (p : ℕ) {Y : Type*} (I : Y → Ideal (𝓞 K))
    (c : Y → 𝓞 K) (d : ∀ i, 𝓞 K ⧸ I i) (xs : List Y) {a : 𝓞 K}
    (hprod : (xs.map c).prod = (N : 𝓞 K) * a) (z : 𝓞 K) :
    xs.foldl (fun x i => c i * x + scaledDigitRep p N (d i)) z =
      N * (a * z + correctedFold 1 0
        (xs.map (fun i => (c i,unscaledDigitRep p N (d i))))) := by
  have hh := correctedFold_normalize (N := N) (a := a) z
    (xs.map (fun i => (c i,unscaledDigitRep p N (d i))))
    (by simpa only [List.map_map,Function.comp_def] using hprod)
  rw [correctedFold,List.foldl_map] at hh
  exact hh

/-- A bound for the accumulated noise after division. Only the
unscaled digit bound enters, even at the last instruction. -/
theorem correctedFold_bound (xs : List (𝓞 K × 𝓞 K)) (σ : K →+* ℂ) {B D : ℝ}
    (hB : 1 ≤ B) (hD : 0 ≤ D)
    (h : ∀ x ∈ xs, ‖σ (x.1 : K)‖ ≤ B ∧ ‖σ (x.2 : K)‖ ≤ D) :
    ‖σ (correctedFold (R := 𝓞 K) 1 0 xs : K)‖ ≤ xs.length * D * B ^ (xs.length - 1) := by
  have hB' := zero_le_one.trans hB
  induction xs using List.reverseRecOn with
  | nil => simp [correctedFold,RingOfIntegers.coe_eq_algebraMap]
  | append_singleton ys a ih =>
    obtain ⟨hb,hd⟩ := h a (by simp)
    have hi := ih fun y hy => h y (List.mem_append_left _ hy)
    have he : correctedFold 1 (0 : 𝓞 K) (ys ++ [a]) =
        a.1 * correctedFold 1 0 ys + a.2 := by simp [correctedFold]
    have hn : ‖σ (correctedFold (R := 𝓞 K) 1 0 ys : K)‖ ≤ ys.length * D * B ^ (ys.length - 1) := hi
    have hu : B * (ys.length * D * B ^ (ys.length - 1)) ≤ ys.length * D * B ^ ys.length := by
      cases ys.length with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ]; exact le_of_eq (by ring)
    rw [he,RingOfIntegers.coe_eq_algebraMap,map_add,map_mul,map_add,map_mul,
      List.length_append,List.length_singleton,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hmul := (mul_le_mul hb hn (norm_nonneg _) hB').trans hu
    have hlast := hd.trans (le_mul_of_one_le_right hD (one_le_pow₀ hB (n := ys.length)))
    exact (add_le_add hmul hlast).trans_eq (by ring)

end
end Period

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {N : ℕ}

/-- The auxiliary factor is a unit at the selected place. -/
theorem abv_coprime_one (hN : Nat.Coprime N v.resPrime.val) : v.abv (N : K) = 1 := by
  have hn := v.resPrime.property.coprime_iff_not_dvd.mp hN.symm
  have h : v.abv ((N : 𝓞 K) : K) = 1 := le_antisymm (v.abv_le_one _)
    (not_lt.mp ((v.abv_lt_one_iff _).not.mpr ((v.natCast_mem _).not.mpr hn)))
  simpa only [RingOfIntegers.coe_eq_algebraMap,map_natCast] using h

theorem split_log_upper_mul (c : 𝓞 K) (hN : Nat.Coprime N v.resPrime.val)
    (hdiv : c ∣ (v.resPrime.val : 𝓞 K) * N) :
    c ≠ 0 ∧ -log (v.abv (c : K)) ≤ log (v.resPrime.val : ℝ) := by
  obtain ⟨b,hb⟩ := hdiv
  have hp : (v.resPrime.val : K) * N = (c : K) * b := by exact_mod_cast hb
  have hp0 : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hl : (v.resPrime.val : ℝ)⁻¹ ≤ v.abv (c : K) := by
    rw [← v.abv_resPrime,← mul_one (v.abv _),← abv_coprime_one hN,← map_mul,hp,map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one b)
  have hc : c ≠ 0 := by
    intro he
    rw [he,RingOfIntegers.coe_eq_algebraMap,map_zero,map_zero] at hl
    exact (inv_pos.mpr hp0).not_ge hl
  have ht := log_le_log (inv_pos.mpr hp0) hl
  rw [log_inv] at ht
  exact ⟨hc,by linarith⟩

variable {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series}
    {S : Set ℝ} {T : ℝ} {I : Sector}

/-- The loss from an old marker is unchanged by the correction. -/
theorem restore_marker_mul {M : ℝ} (hM : 0 < M) (hs : IsBand S)
    (hfreq : ∀ r ∈ S, M ≤ r) {z d : W.Val (fun _ => 𝓞 K)}
    {c : 𝓞 K} (hN : Nat.Coprime N v.resPrime.val) (hdiv : c ∣ (v.resPrime.val : 𝓞 K) * N)
    (hd : W.Typed I d) (hd₀ : W.At 0 d) (hdT : W.At (up T) d)
    (hw : L.RealizesProfile W (.full I) (rise 0 T S) (c • z + d)) :
    L.RealizesProfile W (.full I)
      (rise 0 (T - κ * log (v.resPrime.val : ℝ) / M) S) z := by
  have hrad := (hs.window_rise 0 T).toRadial
  have hv : L.RealizesProfile W (.full I) (rise 0 T S) d :=
    .of_at hd hd₀ hdT hrad (by intro r _; unfold rise; split <;> simp)
  have hh := hw.sub hv
  rw [add_sub_cancel_right] at hh
  obtain ⟨hc,hlog⟩ := split_log_upper_mul c hN hdiv
  have hx := (ScaledModel.RealizesProfile.smul_iff hrad hc).mp hh
  refine hx.mono (hrad.tilt (L.val_glob hc).nonneg)
    (hs.window_rise 0 _).toRadial ?_
  intro r hr
  by_cases hm : r ∈ S
  · rw [rise_of_mem _ _ hm, rise_of_mem _ _ hm]
    apply max_le_max le_rfl
    refine sub_le_sub (le_max_right _ _) ?_
    have hlog0 : 0 ≤ log (v.resPrime.val : ℝ) :=
      log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog L.nonneg) hr.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg L.nonneg hlog0) hM (hfreq _ hm))
  rw [rise_of_notMem _ _ hm]
  exact le_max_left _ _

end TwoBand.Calibration
