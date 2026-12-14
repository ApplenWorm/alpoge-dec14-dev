import P.M75136

set_option autoImplicit false
noncomputable section
namespace w581521.w882884
open MvPowerSeries IsLocalRing w581521.w397618 w581521.v169275 w581521.v169275.P w581521.w243304
open w581521.w397618.w534253 hiding X ext
open w572068 (w962288)

theorem w036397 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem w711235 {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (w029378 (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : w509195 T} {x : T.X} {I : w529675 m} {τ : w213904 T}
theorem w313207 {σ : Type} (F : MvPowerSeries σ V) : w943200 V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (w783424 ⟨_, F, rfl⟩).trans (by rw [w667732])
theorem w766836 {σ : Type} {F : MvPowerSeries σ ℂ} (h : w387077 V F) (i : σ) : w387077 V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem w552403 {σ : Type} : w943200 V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem w611785 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : w943200 V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def w557457 (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | w387077 V F ∧ ∀ b, w943200 V (pderiv b F)}
  mul_mem' a b := ⟨w054207 a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact w193066 (by rw [mul_comm]; exact w047662 (b.2 i) a.1) (by rw [mul_comm]; exact w047662 (a.2 i) b.1)⟩
  one_mem' := ⟨w647310.2 (one_mem _), fun i => by simpa using w552403⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact w193066 (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨w647310.2 (zero_mem _), fun i => by simpa using w552403⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using w802456 w552403 (a.2 i)⟩
theorem w354878 {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ w557457 V σ := ⟨w077329 h, fun i => by simpa using w552403⟩
theorem w864721 {σ : Type} {F : MvPowerSeries σ ℂ} (h : w943200 V F) : F ∈ w557457 V σ := ⟨w974869 h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem w589893 {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : w387077 V F) : F ^ p ∈ w557457 V σ :=
  ⟨w647310.2 (pow_mem (w647310.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact w047662 (w611785 l) (w054207 (w647310.2 (pow_mem (w647310.1 h) _)) (w766836 h i))⟩
theorem w943403 (G : w161820 m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.w420516.1
theorem v138830 (G : w161820 m V p) (c : w082618 m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.w321603 (K := ⊤) c.1.1
  simp only [v674267, map_mul (T.ev x)] at u
  exact (w262505 (c.1.1 _) (e _ (v904923 G I)) (w262505 (e _ (m.w583846 V a)) (mul_mem (c.1.1 _) (e _ (v904923 G I))) u).2).1
def w544947 (I : w529675 m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem w211038 (a : Fin T.n → Fin p) : w544947 I a ∈ m.A V ⊤ ∧ T.v593690 (∑ _ : Fin T.n, p) (w544947 I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.w643224 V _) _) (pow_mem (m.w643224 V _) _), w818543 _ fun b _ => by
    simpa using w288762 (w596766 (I 0) (p - a b)) (w596766 (I b.succ) (a b))⟩
theorem w212319 (G : w161820 m V p) (c : w082618 m V x I τ) (F : (Fin T.n → Fin p) → v071449 T ℂ) (h : ∀ a, F a ∈ w557457 V _)
    (e : w943200 V (∑ a, F a * τ (w544947 I a))) (a) : w943200 V (F a) := by
  have := w620971 G.1 (w943403 G)
  choose F' r using fun a => w647310.1 (h a).1
  let t : Fin (T.n + 1) → v071449 T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (w313207 (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [w544947, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := w160686 p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, w036397, (w313207 (pderiv _ _)).1 (by rw [← w036397, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, w313207]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((w768150 ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (v138830 G c)

variable (m V p) in
def w293591 (Φ : w509195 T) (w : ValuationSubring T.Ω) : Prop := m.v878938 V w ∧ m.v878938 V (w601501 Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.v593690 d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.v593690 k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.v657442 V ⊤
variable (p Φ) in
abbrev v694194 (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure w239205 (Φ : w509195 T) (w : ValuationSubring T.Ω) : Prop where
  w648733 : m.v878938 V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (v694194 p Φ i l)) < 1
variable (m V A w) in
def w070497 : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.v593690 j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem w613064 : T.ι f ∈ w601501 Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (w584038 _ f))
theorem w512988 : (w601501 Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (v974137.T.w308652 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (w584038 _ f)))
theorem w489947 (u : m.v878938 V w) (a : γ ∈ m.Γ) : m.v878938 V (w601501 (T.ρ γ) w) := u.v663963 a
theorem w876948 (b : w497977 s g Φ) (i l : m.κ) : T.v593690 (1 + p) (v694194 p Φ i l) ∧ v694194 p Φ i l ∈ T.v062926 (m.Γ ⊓ w391106 g m.Γ) :=
  have z := fun i => w154429 (H := m.Γ) (A := m.Γ ⊓ w391106 g m.Γ) inf_le_left (m.w053239 i)
  ⟨w960631 (w288762 ((w765984 b).2 (m.w617143 i)) (w596766 l p)) (w288762 ((w765984 b).2 (m.w617143 l)) (w596766 i p)), (w409063 _).sub_mem
    ((w409063 _).mul_mem (w995280 b (m.w053239 i)) ((w409063 _).pow_mem (z l) p)) ((w409063 _).mul_mem (w995280 b (m.w053239 l)) ((w409063 _).pow_mem (z i) p))⟩
theorem w174216 (u : m.v878938 V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (w470140 m V i)).1
theorem w539680 (G : w161820 m V p) (u : m.v878938 V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.w291283 u
  exact (w558391.v928440 k).imp fun i => (w558391.w223684 T.ι w (w174216 u) c).1 e i
theorem w239205.w986091 (F : w239205 m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (w262505 (F.mem l) (pow_mem (w174216 F.w648733 i) p) (w305471 (by simp [e, h]) this)).1
theorem w239205.w636913 (F : w239205 m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.w349825 (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.w648733.w220534 c).2 a) F.mem
theorem w239205.v955376 (ge : w802107) (w842588 : w256031) (G : w161820 m V p) (b : w497977 s g Φ) (F : w239205 m V p Φ w) : w293591 m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.w300491 V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.w344779
  obtain ⟨I, τ, c⟩ := (w842588 T m V p G x).1 k
  replace w842588 := (w842588 T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.w648733.v791575 (a := w470140 m V _) fun h => (w558391.w992355 k.1 h).ne (v138830 G c)
  have u1 := F.w986091 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have w780697 : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := w731930 (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.v593690 j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (w379738 _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (w626910.1 u1).1
    rw [← w747653 u1, d 1 _ (m.w617143 i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have w882258 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.w349825 (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (w185959 c)]; exact mul_mem (pow_mem (w097851 w780697) 0) (F.w636913 _ (m.w320738 a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.w617143 i)]; exact mul_mem (pow_mem (w097851 w780697) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have w575353 : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => w768150 _
  have r1 : ∀ a a', r ψ w882258 a = r T.ι (fun a h => (F.w648733 ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (w768150 _))
  have sp : m.v657442 V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.w636913) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (w575353 _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.w648733.w246155 e).2 l)
  have gb : m.v878938 V (w601501 Φ w) := fun a => ⟨w613064.2 (F.w636913 a a.2), w512988.trans ((w575353 _ F.w636913 a).symm.trans ⟨ge T m V p G _ _ (w470140 m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((w557457 V _).comap ((τ : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.w648733 ⟨a, h⟩).1)).comap (r ψ w882258)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.w349825 (fun e a => ⟨⟨_, m.w320738 a⟩, ⟨⟨_, m.w320738 a⟩, show τ (algebraMap _ _ e) ∈ w557457 V _ by
      rw [AlgHom.commutes]; exact w354878 a, ((r1 _ _).2 (by simp [d 0 _ (w185959 e)])).symm⟩, rfl⟩) fun i => ⟨w470140 m V i, ⟨w470140 m V i ^ p,
        show τ (m.z i ^ p) ∈ w557457 V _ by rw [map_pow]; exact w589893 (w943403 G) (w842588 (w470140 m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.w648733, gb, _, w544947 I, w211038, fun j a h e i => (gb _).2.1 (w512988.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ w557457 V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have w991243 : w.valuation (ν ^ j) = 1 := by simp [w780697]
    have := w212319 G c _ a1 (by
      have := (w842588 _).2.2 ((F.w648733 (∑ i, a' i * ⟨_, (w211038 (I := I) i).1⟩)).2.1 (by
        rw [← w747653 w991243] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.w648733 ⟨_, (w211038 (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← w747653 w991243, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.w648733 _).2.2 ((w842588 _).2.1 this))
  have := Fact.mk G.1
  have := w620971 G.1 (show w.valuation p < 1 by simpa using (F.w648733.w246155 p).2 (by simpa using w943403 G))
  have := w620971 G.1 (w943403 G)
  set a := MvPolynomial.aeval (w470140 m V ∘ I) P with ha
  have e : r ψ w882258 a = 0 := (w575353 _ _ a).2 (w503012 ψ fun k => by
    rw [d k _ (w279595 _ k), ← w945382 b]
    exact w582571 (pow_mem (w097851 w780697) k) (w812407 (f := Φ a.1) G F.w648733 (fun k => by rw [w945382 b]; exact F.w636913 _ (m.w022803 a.2 k)) ((w575353 _ F.w636913 a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ w882258).comp (MvPolynomial.aeval (w470140 m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.w648733 ⟨a, h⟩).1).comp (MvPolynomial.aeval (w470140 m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (w470140 m V (I i)) (w470140 m V (I i) ^ p)).2 (z _)) P
  have := (w842588 a).2.2 ((F.w648733 a).2.1 ((w575353 T.ι (fun a h => (F.w648733 ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine w711235 G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((w313207 (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* v071449 T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (w470140 m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [w470140] using c.2.2.2 i) P ▸ this

end w581521.w882884
