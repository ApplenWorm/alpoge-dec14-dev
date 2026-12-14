import P.M89595

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729
open Lie (v298013)
open w692049 (w555103)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : w555103 n l} {μ : Fin l → ℤ}

def v993865 : Prop := w632955 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ w476069.G e.H Λ (⊤ : Subring A), v298013 e.H.L g
theorem w951289 (rel : w476069.w243048) : v993865 := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((v387606.coprime_iff_not_dvd.2 fun d => l.not_ge (v387606.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem w271724 : w632955 fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], w590302 p A → w559729.w161820 e.H e.μ A := fun _ _ g _ =>
  (v392561 g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ v387606 l (w725154 e.tow681938)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem w145165 (el : w760503) (q : p.Prime) (h : w590302 p S) {η : R →+* S} (w368920 : w377851 p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h w368920 I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem w190659 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ w476069.G H Λ (⊤ : Subring W), v298013 H.L g) {σ : W →+* W} {x} (h : x ∈ v885827 p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * w225860 p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (w141970 (u _ _ a.1).1), w225860, w225860, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem w233487 (h : w590302 p A) (k : (w584435 p A).IsMaximal) (k' : w584435 p B ≠ ⊤) (f : A →+* B) {g : w427199 n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (w113031 h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ w669836 f d)) (w141970 u)))
theorem w723112 (w : w371044 p W) (h : w590302 p T) (k : w584435 p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : w427199 n W} {a b ε : w427199 n A} {g : w427199 n T}
    (i : x * x' = (p : W) ^ N • 1) (w026888 : IsUnit a) (ub : IsUnit b) (w036358 : IsUnit ε) (w924294 : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := w794719 w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := w026888.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((w036358.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (w141970 vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => w054314 s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (w992154 s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((w233487 w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul w924294).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 w026888), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (w141970 w026888)]
  · rw [Matrix.map_mul, Matrix.map_mul, w769529 (w141970 w026888), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (w141970 vb), mul_nonsing_inv_cancel_right _ _ (w141970 va)]
theorem w403903 {V : w798693 p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : w427199 n V.S) (x : w427199 n W) (ε : w427199 n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem w207745 {f : A →+* B} (s : v795985 p f) : v795985 p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : w380013.w413510 m A) d, MvPowerSeries.coeff d ((p : w380013.w413510 m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem w438305 (s : w380013.w413510 1 A) : (X 0 : w380013.w413510 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w765817 {j : e.W →+* O} {φ} (h : w043594 e j φ) : w733712 p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, w748126⟩
def w460411 : Prop := w632955 fun {D _ p _} e _ => w608355 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
  ∀ x₁ x₂ Γ (g : w427199 e.s.N O), w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) → IsUnit g → w760293 e N a a₁ κ₁ j x x₁ Γ →
    w760293 e N a a₂ κ₂ j x x₂ (g * Γ) → w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem w317477 (w : w460388) (w430807 : w703814) (w410163 : w258687) (w910061 : w748115) (w951289 : v993865) (w603763 : w433442) (pr : w005411) (w210497 : w279018) (st : w716099) (w731930 : w059462) : w460411 :=
  w722487 w951289 <| w722487 w603763 <| w722487 pr <| w722487 w210497 <| w722487 st <| w722487 w731930 <| w220504 fun D 𝒞 p _ e _ h3 _ w731930 _ st _ w210497 _ pr _ w603763 _ w951289 M w335936 a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h w924294 P₁ P₂ => by
  have k := w788783 w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := w210497 M w335936 a m O j φ x G (4 * N + 1) (w765817 o)
    (pr M w335936 a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((w603763 _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((w603763 _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, w747348, w583709, w462446⟩ :=
    st N M w335936 a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, w188269, ⟨-, -, h₂, a2, F₂⟩, c1, c2, w915672⟩ :=
    st N M w335936 a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((w603763 _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, w080042, w773159⟩ := w938532 k w910061 w410163 h₁ h₂
  obtain ⟨v, s1, rfl⟩ := w773159 T₂ (i₂.comp w₁) w₂ w188269.1.2 (by rw [c1, ← w747348]; rfl)
  obtain ⟨n', q⟩ := w190659 (w725154 e.tow681938) (w951289 _ fun _ => w673894 k.2.1.2) l₁
  replace F₁ := F₁.pull w w430807 w410163 r1
  replace F₂ := F₂.pull w w430807 w410163 r2
  have d1 := w403903 ρ₁ π₁ g₁ n₁ I.e
  have d2 := w403903 ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, w080042] at d2
  obtain ⟨c, w905775, w383179, w550517⟩ := w723112 k w188269.1 w188269.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (w924294.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (w915672.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) w462446).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (w383179.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, w080042] at F₂
  have := ((w603763 _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (w731930 M w335936 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c w905775 F₁ F₂)).1 T₂ v
  rw [w550517, ← r2.w403562, ← h₂.w403562, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, w583709, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((w603763 _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((w765817 o).v609327 ((u.comp u₁).comp w188269)) w188269.1.1 this

def w620168 : Prop := w632955 fun {D _ p _} e _ => w608355 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ w784683 D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → w394300 e a φ' x G → w394300 e a' φ' x' G' → IsUnit (w644965 e.H e.μ G) →
    w697109 φ' G G' Γ → w925180 e.H e.μ Γ → w760293 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → w760293 e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem w399783 (w : w460388) (el : w760503) (w410163 : w258687) (sr : w300258) (w120220 : w711959) (w609940 : w854589) (w292559 : w183076) (w951289 : v993865) (w603763 : w433442) (pr : w005411) (w210497 : w279018) (st : w716099)
    (w357546 : w610366) : w620168 := w722487 (toE (toP w120220)) <| w722487 (toE (toP w609940)) <| w722487 w292559 <| w722487 w951289 <| w722487 w603763 <| w722487 pr <| w722487 w210497 <| w722487 st <| w722487 w357546 <|
  w220504 fun D 𝒞 p _ e _ h3 _ w357546 _ st _ w210497 _ pr _ w603763 _ w951289 _ w292559 _ w609940 _ w120220 M w335936 a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨w535676, la, f1⟩
    ⟨w914706, lb, f2⟩ h cm w379032 P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, v387606.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, w652736, i₀, z, l, nb, u₀, e1, e2⟩ := w210497 M w335936 a m O j φ _ _ (4 * N + 1) (w765817 o)
    (pr M w335936 a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨w535676, la, w529939 f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (w303627 _).symm)
  have Q := ((w603763 _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, w747348, w583709, w462446⟩ := st N M w335936 a m J φ₀ I l nb a' m' κ k T₀ w652736 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, w857491, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ v387606 u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* w380013.w413510 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have w823203 : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have w748634 : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ v387606 o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ v387606.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (w857491.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (w857491.2.2.1 0))⟩)
  have pm : (p : w380013.w413510 1 T) ∈ Ideal.span (insert (p : w380013.w413510 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : w380013.w413510 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun w747348 _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (w823203 _).symm)]
    exact Ideal.mem_of_dvd _ (w438305 _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ v387606 V.pad V.w368920 _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have w624511 : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have w886459 : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have w407511 : s.comp (π.comp I.x) = τ.comp x := w145165 el v387606 ⟨a.w589363, a.w619158⟩ (w958002 a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : w380013.w413510 1 T) ▸ sub_mem (s1 _) (x0 r))
    (w144463 fun r => (congrArg s (F.nb.1.1 r)).trans (w886459 r))
  have w215507 : constantCoeff.comp s = v := w145165 el v387606 V.pad V.w368920 u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (w584435 p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun w624511 c)) fun r => by
      simpa [w886459, w823203] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun w747348 _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := w190659 (w725154 e.tow681938) (w951289 _ fun _ => w673894 (w788783 w e.toLoc).2.1.2) ln
  obtain ⟨w207706, w816711, -⟩ := w357546 M w335936 a m a' m' N κ V _ _ _ F
  have ok := (((w292559 _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := w609940 _ _ _ ok T rfl (Fin 1) _ _ (e.v157470 a w535676) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 (v599770 I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (w141970 a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨w384863 w379032 τ, w120220 _ _ _ ((w292559 _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok w857491 (w529939 f1 w748634) (w529939 f2 w748634) (w957214 cm w748634)⟩
      ⟨w384863 w816711 s, fun d _ => w407511 ▸ w341578 w w410163 F.fl pa s w535676 w914706 d⟩)
    ((congrArg (RingHom.comp · y) w215507).trans (w583709.trans (RingHom.ext fun r => (w823203 _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) w215507).trans (w462446.trans (Matrix.ext fun r t => (w823203 _).symm)))
  have := ((w603763 _ N a m a' m' κ _ _ _ _ _).2 w207706).1 _ s
  rw [w624511, w407511, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.w403562, w747348, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((w603763 _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using w669836 ϑ.symm.toRingHom (w207745 ((w765817 o).v609327 u') _ d)) pa.1 this

end w581521.w556393
