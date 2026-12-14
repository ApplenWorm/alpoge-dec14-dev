module
public import P.M56476

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.Core (w647678)
open w439130.w966260.v542217 (w007973)

section w652623
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma w652623.mul {a b : ℕ} {P P' : v129527 S fun _ : κ => m + 1} (hP : w652623 p m a P)
    (hP' : w652623 p m b P') : w652623 p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma w652623.pow {a : ℕ} {P : v129527 S fun _ : κ => m + 1} (hP : w652623 p m a P) (n : ℕ) :
    w652623 p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end w652623

namespace w746244

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def w016559 (p : ℕ) (m : ℕ) {κ : Type} (a : v174850 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => w724118 p m v.1.2) a

def w552253 (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (v129527 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < w016559 p m a})

lemma w576096 (v : v973332 fun _ : κ => m + 1) : 0 < w724118 p m v.1.2 := by
  have w573381 := v.2
  unfold w724118
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at w573381; omega)

lemma w199375 {a : v174850 fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < w016559 p m a := by
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.mp ha
  unfold w016559
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • w724118 p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr w573381))
  exact Nat.mul_pos (Nat.pos_of_ne_zero w573381) (w576096 v)

omit [Fact p.Prime] in
lemma w642983 {w : ℕ} {P : v129527 S fun _ : κ => m + 1} :
    P ∈ w552253 p m κ S w ↔ ∀ a ∈ P.support, w < w016559 p m a := by
  unfold w552253
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold w016559
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma w116898 {w : ℕ} {P : v129527 S fun _ : κ => m + 1}
    (hP : P ∈ w552253 p m κ S w) {I : v174850 fun _ : κ => m + 1} (hI : w016559 p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (w642983.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma w664738 {P : v129527 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    w652623 p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact w199375 this

lemma w133353 {P : v129527 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ w552253 p m κ S w := by
  rw [w642983]
  intro a ha
  have := (w664738 (p := p) (m := m) hP).pow (w + 1) a ha
  unfold w016559
  omega

lemma w710662 {w : ℕ} {F : v129527 S fun _ : κ => m + 1} (hF : w652623 p m w F)
    (c : v129527 S fun _ : κ => m + 1) {I : v174850 fun _ : κ => m + 1} (hI : w016559 p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab w713276
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact w713276 (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := w199375 (p := p) (m := m) hα
      have h3 : w016559 p m I = w016559 p m α + w016559 p m β := by
        rw [← hab]; unfold w016559; rw [map_add]
      unfold w016559 at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma w017523 {w : ℕ} {b : v129527 Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (w552253 p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (w552253 p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (w552253 p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact w133353 (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma w028202 {w : ℕ} {F G a b : v129527 Ω fun _ : κ => m + 1} (hF : w652623 p m w F)
    (h : Ideal.Quotient.mk (w552253 p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (w552253 p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : v174850 fun _ : κ => m + 1} (hI : w016559 p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (w552253 p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, w573381⟩ := (w017523 (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, w573381]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := w116898 (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact w116898 (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [w016559])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, w710662 hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma w921093 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    w647678 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma w480998 {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : w300491 p ι S} (h : ∀ l, w647678 (m + 1) (x l) (x' l)) (Q : v129527 K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma w201548 {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : w300491 p ι S) (Q : v129527 K dep) :
    f (ev K dep x Q) = ev K dep (w300491.map f.toRingHom x) Q := by
  unfold ev w300491.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def w518335 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (v129527 S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * w317477 p (fun _ : μ => m + 1) S k

def w518158 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    v129527 S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := v973332 fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma w689248 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (w518158 m c) = 0 := by
  unfold w518158
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def w860325 (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    v129527 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-w518158 m c) ^ i

lemma w439974 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (w518158 m c) = w518158 m (f ∘ c) := by
  simp only [w518158, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma w358902 (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (w860325 m w t c) = w860325 m w (f t) (f ∘ c) := by
  unfold w860325
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, w439974]

variable (p) in
def w340311 (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    w300491 p (Option ι ⊕ ι) (v129527 S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (w518335 m u (y none))
      fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (w860325 m w (t l) (y (some l)))

lemma w732962 {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (w317477 p dep S k) = w317477 p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma w703361 (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (w518335 m a c) = w518335 m (WittVector.map f a) (f ∘ c) := by
  unfold w518335
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, w732962, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma w289967 (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    w300491.map (MvPolynomial.map f) (w340311 p m w u u' t y) =
      w340311 p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [w300491.map, w340311, w703361]; rfl
  · simp [w300491.map, w340311, w703361, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, w358902]
    rfl

lemma w667584 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : w647678 (m + 1) a a') (c : μ → S) : w647678 (m + 1) (w518335 m a c) (w518335 m a' c) := by
  have hC : w647678 (m + 1) (WittVector.map (C : S →+* v129527 S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [w921093] at hC ⊢
  unfold w518335
  rw [map_add, map_add, hC]

lemma w954486 {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : w647678 (m + 1) u v)
    (hu' : ∀ l, w647678 (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : v129527 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (w340311 p m w u u' t y) R = ev K _ (w340311 p m w v v' t y) R := by
  apply w480998
  rintro ((_ | l) | l)
  · exact w667584 m hu _
  · simp only [w340311, Sum.elim_inl, Option.elim, h0]
    exact w667584 m (hu' l) _
  · exact fun _ _ => rfl

lemma w338291 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (w518335 m a c).coeff 0 = C (a.coeff 0) + w518158 m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : w518335 m a c = w518335 m a c)
  simp only [w518335, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, w317477, w518158]

end Witt

end w746244

end w439130.V.v817492
