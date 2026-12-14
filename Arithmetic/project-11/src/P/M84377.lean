import P.M09440
import P.M81211
import P.M14500

open MvPolynomial w357961.w560388.w846893

noncomputable section
namespace w439130.w286904
namespace w895247

section Lift
variable (p m : ℕ)

def w949238 : v973332 (w158898 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def w230446 (l : Fin 3) (v : v973332 (w158898 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : v174850 (w158898 3 (m + 1)) →+ v174850 (w158898 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (v514491 m)).comp (Finsupp.weight (w230446 p m 1)) +
    (Finsupp.singleAddHom (w949238 m)).comp (Finsupp.weight (w230446 p m 2))

theorem v410486 (a : v174850 (w158898 3 (m + 1))) :
    lift p m a = a + Finsupp.single (v514491 m) (Finsupp.weight (w230446 p m 1) a) +
      Finsupp.single (w949238 m) (Finsupp.weight (w230446 p m 2) a) := rfl

theorem w268949 (l : Fin 3) : w230446 p m l (v514491 m) = 0 := by simp [w230446, v514491]

theorem w545990 (l : Fin 3) : w230446 p m l (w949238 m) = 0 := by
  simp [w230446, w949238]

theorem w485017 : v514491 m ≠ w949238 m := by
  intro h
  have := congrArg (fun v : v973332 (w158898 3 (m + 1)) => v.1.1) h
  simp [v514491, w949238] at this

theorem w003096 (l : Fin 3) (a : v174850 (w158898 3 (m + 1))) :
    Finsupp.weight (w230446 p m l) (lift p m a) = Finsupp.weight (w230446 p m l) a := by
  simp [v410486, Finsupp.weight_single, w268949, w545990]

theorem v503235 : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (w949238 m) (Finsupp.weight (w230446 p m 2) b) -
      Finsupp.single (v514491 m) (Finsupp.weight (w230446 p m 1) b)) ?_
  intro a
  simp only [w003096]
  rw [v410486, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def w456778 : v129527 K (w158898 3 (m + 1)) →ₐ[K] v129527 K (w158898 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem w510367 (a : v174850 (w158898 3 (m + 1))) (c : K) :
    w456778 p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single

theorem w839413 (F : v129527 K (w158898 3 (m + 1))) (a : v174850 (w158898 3 (m + 1))) :
    (w456778 p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [w510367, coeff_monomial, coeff_monomial]
    simp only [(v503235 p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem w000255 (v : v973332 (w158898 3 (m + 1))) : w456778 p m K (X v) =
    X v * X (v514491 m) ^ w230446 p m 1 v * X (w949238 m) ^ w230446 p m 2 v := by
  rw [X, w510367, v410486, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem w995281 {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (w317477 p dep K l).coeff j =
      (if h : j < dep l then X (σ := v973332 dep) ⟨(l, j), h⟩ else 0 : v129527 K dep) := rfl

end Lift

section Weight
variable (p m : ℕ)

theorem w667169 {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ)
    (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a =
      (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def w915458 : v973332 (w158898 3 (m + 1)) → ℤ := fun v =>
  (w230446 p m 1 v : ℤ) - if v = v514491 m then 1 else 0

theorem w218635 (v : v973332 (w158898 3 (m + 1))) :
    w915458 p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have w573381 : v = v514491 m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [w915458, w230446, w573381]
  split_ifs <;> simp_all

theorem w304458 (a : v174850 (w158898 3 (m + 1))) :
    Finsupp.weight (w915458 p m) (lift p m a) = -(a (v514491 m) : ℤ) := by
  unfold w915458
  rw [w667169, w003096, v410486]
  simp [(w485017 m).symm]

def w415241 : v973332 (w158898 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def w272743 (e : ℕ) : v973332 (w158898 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = w415241 m then (e + 1 : ℤ) else 0

theorem w016467 (e : ℕ) (v : v973332 (w158898 2 (m + 1))) :
    w272743 p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have w573381 : v = w415241 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [w272743, w573381]
  split_ifs <;> simp_all

theorem w310932 (e : ℕ) (a : v174850 (w158898 2 (m + 1))) :
    Finsupp.weight (w272743 p m e) a = (w731930 p a 0 : ℤ) - a (w415241 m) * (e + 1) := by
  unfold w272743
  rw [w667169]
  rfl

end Weight

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem w133088 (l : Fin 3) (v : v973332 (w158898 3 (m + 1)))
    (w573381 : v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX : ∀ j (hj : j < m + 1), w456778 p m K (X (w711854.v538665 l j hj)) =
      X v ^ (if j = 0 then 0 else p ^ j) * X (w711854.v538665 l j hj)) :
    WittVector.map (w456778 p m K : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w158898 3 (m + 1)))
      (w317477 p (w158898 3 (m + 1)) K l) =
      WittVector.teichmuller p (X v) * w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, w548559.w704070]
  simp only [w995281, w548559.w261492, WittVector.coeff_mk]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst w573381
      simp [w711854.v538665]
    · simp [w711854.v538665, hj.ne']
  · simp [h, show j ≠ 0 by omega]

theorem w089160 :
    WittVector.map (w456778 p m K : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w158898 3 (m + 1)))
      (w317477 p (w158898 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (v514491 m)) * w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 1).coeff :=
  w133088 p m K 1 (v514491 m) rfl fun j hj => by
    rw [w000255]
    split_ifs with h0 <;> simp [w230446, w711854.v538665, h0, v514491, mul_comm]

theorem w860183 :
    WittVector.map (w456778 p m K : v129527 K (w158898 3 (m + 1)) →+* v129527 K (w158898 3 (m + 1)))
      (w317477 p (w158898 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (w949238 m)) *
        w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff :=
  w133088 p m K 2 (w949238 m) rfl fun j hj => by
    rw [w000255]
    split_ifs with h0 <;> simp [w230446, w711854.v538665, h0, w949238, mul_comm]

def w871623 (f : ℕ) : WittVector p (v129527 K (w158898 3 (m + 1))) :=
  w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 1).coeff *
    w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff ^ f

def w091474 (e f : ℕ) (v : v973332 (w158898 2 (m + 1))) : v129527 K (w158898 3 (m + 1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (v514491 m) ^ e * X (w949238 m) else (w871623 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem w527296 (f : ℕ) : (w871623 p m K f).coeff 0 = 1 := by
  simp [w871623, WittVector.mul_coeff_zero, w548559.w867448.w114204, w548559.w261492]

theorem w315478 (e f : ℕ) :
    WittVector.truncate (m + 1) (w548559.w261492 p fun i =>
      aeval (w091474 p m K e f) ((w317477 p (w158898 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (w871623 p m K f) := by
  refine w711854.w763967.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | w802658
  · simp [w548559.w261492, w527296]
  · simp only [w548559.w261492, WittVector.coeff_mk, w802658.ne', ite_false, w995281, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [w091474, w802658.ne']

theorem w843910 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (v514491 m)) *
      w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 1).coeff) ^ e *
        (WittVector.teichmuller p (X (w949238 m)) *
          w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (v514491 m) ^ e * X (w949238 m)) *
        w871623 p m K f ^ e) := by
  set a := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (v514491 m) : v129527 K (w158898 3 (m + 1))))
  set b := WittVector.truncate (m + 1)
    (WittVector.teichmuller p (X (w949238 m) : v129527 K (w158898 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff)
  have hcoeff : (w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by
    simp [w548559.w261492]
  have w462571 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [w548559.w867448.w282287 hcoeff, hef, ← w548559.w867448.w282287 hcoeff 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [w462571]
    _ = _ := by simp only [a, b, c, d, w871623, map_mul, map_pow]; ring

private theorem w331649 {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (x : WittVector p R) (j : ℕ) :
    φ (x.coeff j) = (WittVector.map (φ : R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm

theorem w555711 [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (w456778 p m K).comp (ev K _ (w213036 p K m e)) =
      (aeval (w091474 p m K e f)).comp (w667821 p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, w667821, w213036, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have w579418 : aeval (w091474 p m K e f) ((w317477 p (w158898 2 (m + 1)) K 0).coeff 0) =
        X (v514491 m) ^ e * X (w949238 m) := by
      simp only [w995281, show 0 < w158898 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [w091474]
    rw [w331649, w331649, map_mul, map_pow, w089160, w860183, map_mul, map_pow,
      WittVector.map_teichmuller, w548559.w009150]
    refine w711854.w763967.1 ?_ j hjm
    rw [w843910 p m K e f hef]
    simp only [RingHom.coe_coe, w579418, map_mul, map_pow, w315478]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, w995281,
      show j < w158898 3 (m + 1) 0 from hjm, dite_true]
    refine (w000255 p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [w230446, w091474]

theorem w974649 (f : ℕ) :
    w548559.w265716 (w548559.w178168 K (w915458 p m)) 1 m (w871623 p m K f) := by
  have hu : w548559.w265716 (w548559.w178168 K (w915458 p m)) 1 m
      (w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 1).coeff) := fun j _ =>
    w706232 (dep := w158898 3 (m + 1)) 1 (c := fun j => 1 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj hj0 => by rw [w218635 p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu' : w548559.w265716 (w548559.w178168 K (w915458 p m)) 0 m
      (w548559.w261492 p (w317477 p (w158898 3 (m + 1)) K 2).coeff) := fun j _ =>
    w706232 (dep := w158898 3 (m + 1)) 2 (c := fun j => 0 * (p : ℤ) ^ j) (by norm_num)
      (fun j hj _ => by rw [w218635 p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).v712382 (by ring)

theorem w240777 (e f : ℕ) (v : v973332 (w158898 2 (m + 1))) :
    w091474 p m K e f v ∈ (w548559.w178168 K (w915458 p m)).F (w272743 p m e v) := by
  rw [w016467]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (w548559.w178168 K (w915458 p m)).mul
        (w548559.w560912.pow _ (w548559.w901833 (R := K) (w915458 p m) (v514491 m)) e)
        (w548559.w901833 (R := K) (w915458 p m) (w949238 m))
      convert h using 2
      · rw [w218635 p m (v514491 m), w218635 p m (w949238 m)]
        simp [h0, hj, v514491, w949238]
      · simp [w091474, h0, hj]
    · convert w974649 p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [w091474, h0, hj]
  · convert w548559.w901833 (R := K) (w915458 p m)
      (⟨(0, v.1.2), v.2⟩ : v973332 (w158898 3 (m + 1))) using 2
    · rw [w218635 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [w091474, h0]

theorem w871960 (e f g : ℕ) (Q : v129527 K (w158898 2 (m + 1))) (hQ : w311122 p K m e g Q) :
    aeval (w091474 p m K e f) (w667821 p K m e Q) ∈
      (w548559.w178168 K (w915458 p m)).F (-(g : ℤ)) := by
  refine w548559.w560912.w380315 _ (w548559.w957124 _) (fun c => ?_) (w272743 p m e) _ _ _
    (fun v _ => w240777 p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using w548559.w789809 (R := K) (w915458 p m) c
  · have h := hQ a ha
    rw [w310932, w415241]
    zify at h
    linarith

end Locus

end w895247

open w895247 in
theorem w361381 : w441839 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (w213036 p K m e) Q
  have hmem : w456778 p m K F ∈ (w548559.w178168 K (w915458 p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (w555711 p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact w871960 p m K e f g Q hQ
  refine w270500.w524617 fun a ha => ?_
  have hlift : lift p m a ∈ (w456778 p m K F).support := by
    rwa [mem_support_iff, w839413, ← mem_support_iff]
  have w696798 := w548559.w731466.1 hmem _ hlift
  rw [w304458] at w696798
  omega

end w439130.w286904
