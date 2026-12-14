import P.M13008

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}

variable {U V : w798693 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem w663403 (el : w760503) (hp : p.Prime) (U : w798693 p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.w368920 I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem w423045 (el : w760503) (w : w371044 p W) (U : w798693 p W m) : w862183 p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := w663403 el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), w782877 u (w972394 w) fun f => e.1 _, e.2⟩⟩
theorem w579587 (el : w760503) (hp : p.Prime) (U : w798693 p W m) (w384715 : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ w584435 p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ w584435 p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := w663403 el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using v011502 U.j (w384715 a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem w044538 (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → w295602 n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem w703348 (d : w927134 A) (v : w295602 n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [w158843, mul_comm]
theorem w177493 {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (w456038 : s + (b * B + e * u) = u' * e + B' * b) (w475049 : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 w456038, ← sub_eq_iff_eq_add.2 w475049]; noncomm_ring
theorem w406464 (E : w161820 H μ A) (z : w135607 H μ Λ Z) (d : w927134 A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : w135607 H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.w343292, E.w085426 z z', L.w611040]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.v224196
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.v224196, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), w286405, Matrix.map_smul _ _ fun a => by simp [i], sq,
    w581521.w568236.w915899.w759003, ← w703348, c, ← two_smul A, smul_smul, E.v224196, mul_add, mul_add, mul_smul_comm, E.w881442 z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem w144116 (E : w161820 H μ A) (z : w135607 H μ ⊤ Z) : ex H Z ∈ w476069.G H ⊤ ⊤ := by
  have o : ∀ i, w135607 H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ w476069.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, w161820.w287139]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : w295602 n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.w758509, smul_pow,
      smul_smul]
    exact w476069.v011509.w808477 (w476069.v011509.w261365 (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), w135607 H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ w476069.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => w135607 H μ ⊤ v ∧ ex H v ∈ w476069.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨w734571.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : w476069.v574918 l)}) a.1 b.1, E.w958366 a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, w161820.w287139 (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem w743805 (r : IsRegular (p : A)) (h : w925180 H μ (w237790 p H μ A * g)) : w925180 H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem w953548 (E : w161820 H μ A) (h : w231902 H Λ g) (f : w925180 H μ g) : IsUnit (v879687 H (-μ) g) :=
  nonsing_inv_nonsing_inv g (w433939 h) ▸ E.v480196.w327616 (w860305 h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.w814055 (w860305 h) (v165967 f (w433939 h))))
theorem w883369 (E : w161820 H μ A) (P : w590302 p A) (w : w102026 p H μ ⊤ G) (f : w925180 H μ G) :
    ∃ Z u, w135607 H (-μ) ⊤ Z ∧ w231902 H (w476069.w095070 ⊤ μ) u ∧ w697109 φ G (w237790 p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, w456038, w475049, g1, g2, c⟩ := E.v386819 P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact w963761 (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (w953548 E h (w743805 P.1 f)))
  obtain ⟨Z, ⟨z, w617143⟩, -⟩ := E.v480196.w641148 w456038 (w953548 E w456038 w475049)
  have hm := w499190.2 ⟨w939312 w456038 (E.v480196.w107602 z), w318516 w475049 (neg_neg μ ▸ (w851701 (c := 0) P z).1), w617143⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.v480196.w881410 z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [w697109] at c
  refine ⟨_, _, w369816 z, w939312 (w860305 (w179757 hm φ)) (w939312 (w499190.2 ⟨g1, w743805 P.1 (w304167 w475049 (w433939 w456038).isRegular (c ▸ w318516 (w384863 w475049 φ) f)),
    g2⟩) hm), ?_⟩
  rw [w697109, ← mul_assoc, ← w531907 (w860305 (w179757 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 (w179757 hm φ))]
def v132842 (a : w151962 n m R) (x : R →+* A) (d : Fin m → w927134 A) (φ : A →+* A) (G : w427199 n A) : w151962 n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem w613442.pull (K : w613442 p H μ) (ok : a.v364617 p H μ Λ) (P : w590302 p A) (w384715 : Lift p φ) (w368920 : w862183 p fun i => x (a.t i)) {d : Fin m → w927134 A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : w664428 p H a φ x G) : (v132842 a x d φ G).v364617 p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(w254398 ok).v113546 (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, w384715⟩, w368920, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.w076561.imp fun e u => ?_, fun i => ?_, (K.wn ok P w384715 f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.w642268, w600122, w045393]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← w044538 (a := v132842 a x d φ G) dt (v132842 a x d φ G).A i]; exact (K.wn ok P w384715 f).2 _
variable (H) in
def v387176 (a : w151962 n m R) (Z : w295602 n R) (G : w427199 n R) : w151962 n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem v386819 {a : w151962 n m A} (E : w161820 H μ A) (ok : a.v364617 p H μ ⊤) (z : w135607 H (-μ) ⊤ Z) (w : w102026 p H μ ⊤ G) (c : w697109 a.φ a.G G (ex H Z)) :
    (v387176 H a Z G).v364617 p H μ ⊤ ∧ ∀ d, w373940 H a (v387176 H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.v480196.w881410 z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((v387176 H a Z G).A i) * ex H Z := fun i => by
    rw [w406464 E.v480196 z, (E.v480196.w107602 z).1.2, ← add_mul, ← L.w512220, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, w373940 H a (v387176 H a Z G) d x x ((ex H Z).map x) := fun x =>
    (w254398 ok).w933898 (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (v387176 H a Z G).A j) * _
      rw [w044538 ok.dt, w044538 ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((w254398 ok).v113546 (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have w583643 : ∀ i j, a.d i ∘ (v387176 H a Z G).A j - a.d j ∘ (v387176 H a Z G).A i = ad H.L A ((v387176 H a Z G).A i) *ᵥ (v387176 H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), w581521.w568236.w915899.w759003] at k
    refine E.inj ((E.v480196.w107602 z).1.1.mul_right_cancel ?_)
    rw [L.w550753, w703348, w703348, L.w343292]
    exact w177493 (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← w703348, ← w703348, ← L.w550753, ← L.w343292]; exact congrArg _ (funext (ok.w642268 i j)))
  have w076561 : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (v387176 H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((w851701 ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.w368920, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (w583643 i j), ok.w076561.imp fun e q => by
    simpa only [fun i j => w076561 i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := w126605 (w266029 (g := ex H Z) (fl (.id A) _) u) (w126605 (w251474 ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← w044538 ok.dt (v387176 H a Z G).A i]; exact this

namespace w613442
variable (K : w613442 p H μ) (ok : a.v364617 p H μ ⊤)
include K ok
theorem w333256 (I : w387077 p H μ σ k a U) (z : U.S →+* A) (P : w590302 p A) (w384715 : Lift p φ) (f : w664428 p H a φ (z.comp I.x) G) :
    w925180 H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, w085608, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, w780697⟩ := I.ok
  have w586492 : w925180 H μ (G₀.map z) := by
    have d := w433939 (w179757 (v599770 e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, w780697]
    exact w384863 (w318516 (v165967 (w384863 e2 _) d) (w318516 (w318516 (w885129 _) (w499190.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.w069961 ok P w384715 _).unique (w013733 w085608 z e.symm) f ▸ w586492⟩
  have r := w499337 P.1 ((K.w113447 P).w549671 (w215020 (K.wn ok U.pad o.pad.2 w085608).1 z))
  have w457948 := w411717 (x := z) w384715 o.pad.2
  obtain ⟨Y, t, -⟩ := K.w649965 ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => w457948 _
  obtain ⟨w279962, t0, rfl⟩ := w085608
  obtain rfl : Y * (w279962 * a.G.map I.x).map z = G := (K.w069961 ok P w384715 _).unique ⟨_, K.w692588 ok P (w660661 z (v011502 z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.w656176 (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, w161820.w287139, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, w304167 w586492 r h⟩ ⟨(K.w094964 ok P _).1, 1, K.w094964 ok P _, w885129 _⟩
  exact (w862183.ext o.w368920 (mem_span_singleton_self _) w457948 fun i => by
    rw [(I.w541791 i).2, ← (I.w541791 i).1]; exact RingHom.congr_fun q _).symm
variable (el : w760503) (w410163 : w258687) (w : w371044 p W) (w384715 : Lift p σ)
include el w410163 w w384715
theorem w348476 (x : R →+* U.S) (w541791 : ∀ i, x (a.t i) = U.t i) (u : IsUnit (w644965 H μ (a.G.map x))) :
    ∃ I : w387077 p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.w113447 P
  have := P.2
  obtain ⟨g, g1, g2⟩ := w215020 ok.wn x
  obtain ⟨Z, ⟨z, w617143⟩, -⟩ := E.w641148 (w860305 g1) (E.w327616 g1 (by rwa [g2, w963761] at u))
  obtain ⟨x', ⟨w457948, Y, t, w223984⟩, -⟩ := K.w656176 ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, w207706⟩ := w579587 el K.hp U w384715 (fun i => x' (a.t i)) fun i => by
    simpa [w541791] using add_mem (w457948 (a.t i)) (Ideal.mem_comap.1 (v011502 x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := w862183.ext ok.w368920 (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (w411717 (x := x) f1 ok.pad.2 f) (w457948 f)) fun i => (congrArg φ (w541791 i)).trans (w207706 i)
  have f : w664428 p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have w605166 : w925180 H μ (Y * a.G.map x) := w304167 w617143 (w433939 (w939312 (w860305 g1) (E.w107602 z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 g1), E.w044714 z, ← mul_assoc]; exact w318516 w223984 (w885129 _))
  obtain ⟨Z, v, z, v1, c⟩ := w883369 (φ := φ) E P (K.wn ok P f1 f).1 w605166
  obtain ⟨-, d, hd, -⟩ := w410163 p W m U w
  obtain ⟨o, fl⟩ := v386819 E (K.pull ok P f1 ((funext w541791).symm ▸ w423045 el w U) (fun i j => (w541791 j).symm ▸ (hd i).2 j) f) z
    ⟨_, (w499190.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨w541791 i, w541791 i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.v480196.w107602 z).1, fun _ _ s => E.w477719 s Z ▸ w144116 (E.v480196.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (w851701 (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem w536752 (I : w387077 p H μ σ k a U) (V : w798693 p W m) (π : U.S →+* V.S) (h : w954675 U V π) : ∃ I', I.w209100 I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, w085608, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, w780697⟩ := I.ok
  have w541791 := fun i => (congrArg π (I.w541791 i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, w207706⟩ := w579587 el K.hp V w384715 (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [w541791] using v011502 π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := w862183.ext o.w368920 (mem_span_singleton_self _) (w411717 f1 o.pad.2) fun i =>
    (congrArg φ (w541791 i)).trans (w207706 i)
  obtain ⟨-, d, hd, -⟩ := w410163 p W m V w
  have w221757 : ∀ δ, w373940 H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => w266029 ((w254398 o).w933898 (mem_span_singleton_self (p : V.S))
    (fun i => w266029 (fl _) (nonsing_inv_mul _ (w433939 (v599770 e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (w433939 (v599770 e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, v132842 I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.w541791 i).1).trans (h.2 i), w541791 i⟩,
    ⟨K.pull o V.pad f1 ((funext w541791).symm ▸ w423045 el w V) (fun i j => (w541791 j).symm ▸ (hd i).2 j) (K.w999071 o V.pad e), f2, _, w179757 u1 π,
      w823931 u0 π, show I.c.G.map π = _ by rw [w780697, Matrix.map_mul, w449680]⟩, ⟨(w179757 (v599770 e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    w384863 e2 π, w221757, _, w013733 w085608 π e, w796729 c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end w613442
theorem w435575 (el : w760503) (w410163 : w258687) : w943314 := w539001 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w w384715 => by
  subst e
  exact ⟨K.w348476 ok el w410163 w w384715, fun _ I => ⟨K.w536752 el w410163 w w384715 I, fun _ _ _ z _ => K.w333256 ok I z⟩⟩

end w581521.w556393.w926680
