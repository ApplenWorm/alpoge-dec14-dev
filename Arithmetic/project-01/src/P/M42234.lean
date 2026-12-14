import P.M05599
set_option autoImplicit false

namespace w740347.v514832
open MvPolynomial IntermediateField Filter w955610 E291425
noncomputable section
variable {σ : w816080}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem w404763 [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : v644959 a (v644959 b x) = x :=
  funext fun j => (w914551 b x (a j)).trans (by rw [h, aeval_X])
theorem w800331 (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (w914551 a b G).symm.trans (by rw [show v644959 a b = X from funext h, aeval_X_left_apply])
theorem w129489 (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem w624867 (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (w129489 h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem w334243 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : v644959 b (c • x) = c • v644959 b x := by
  rw [w084188 h, pow_one]
theorem w846534 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : v644959 b (0 : τ → L) = 0 := by
  simpa using w334243 h (0 : L) 0
theorem w091946 [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem w660917 [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ w874281 O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact w816080.w277953 O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure w635560 (D : w704127 σ) where
  (a b F : Fin (D.M + 1) → w387038 D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  w085426 : ∀ j, bind₁ b (a j) = X j
  w925231 : ∀ j, bind₁ a (b j) = X j
  w425014 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, w816339 (x j)) → ∀ j, w816339 (v644959 a x j)
  w744003 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, w816339 (x j)) → ∀ j, w816339 (v644959 b x j)
  I : Ideal (w387038 D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace w635560
variable {D : w704127 σ} (h : w635560 D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem w714033 (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (v644959 h.a x) G = 0 := fun G g =>
  (w914551 _ _ G).trans (hx _ ((h.hI _).2 (by rwa [w800331 h.w085426])))
theorem w339752 (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (v644959 h.b x) G = 0 := fun G g =>
  (w914551 _ _ G).trans (hx _ ((h.hI _).1 g))
theorem v233583 (hx : ∀ G ∈ D.I, aeval x G = 0) : v644959 h.F (v644959 h.b x) = algebraMap σ.Q L h.c • v644959 h.b (v644959 D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← w914551, ← w914551, sub_eq_zero] at this
  exact this
theorem w415429 (hx : ∀ G ∈ h.I, aeval x G = 0) : v644959 h.a (v644959 h.F x) = algebraMap σ.Q L h.c • v644959 D.F (v644959 h.a x) := by
  have := h.v233583 (h.w714033 hx)
  rw [w404763 h.w925231] at this
  rw [this, w334243 h.ha, w404763 h.w085426]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (w624867 h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem v357690 : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← w914551, ← w914551, h.v233583 fun G => (e G).2]
  exact w145791 h.hom (h.w339752 fun G g => (w914551 _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : v930451 σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := v512875 (h.F j) i
  w691645 i j := w562419 (h.hF j) i
  F := h.F
  lim _ := w912581 _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.v357690
  nd x hx z := by
    have e := h.w415429 hx
    rw [show v644959 h.F x = 0 from z, w846534 h.ha] at e
    rw [← w404763 h.w925231 x, D.nd _ (h.w714033 hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), w846534 h.hb]
theorem w963725 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : v644959 h.a x ∈ D.P :=
  w027120 D.tov930451 h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.w415429 v⟩) hx
    (fun z => hx.1 (by rw [← w404763 h.w925231 x, show v644959 h.a x = 0 from z]; exact w846534 h.hb)) (h.w714033 hx.2.1) (h.w425014 x hx.2.2.1)
theorem w812688 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : v644959 h.b x ∈ h.pre.P :=
  w027120 h.pre D.tov930451 h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.v233583 v).symm⟩) hx
    (fun z => hx.1 (by rw [← w404763 h.w085426 x, show v644959 h.b x = 0 from z]; exact w846534 h.ha)) (h.w339752 hx.2.1) (h.w744003 x hx.2.2.1)
theorem v509008 {x : Fin (D.M + 1) → σ.Q} (hx : v644959 h.a x ∈ D.P) : x ∈ h.pre.P := w404763 h.w925231 x ▸ h.w812688 hx
def w996675 : w704127 σ where
  tov930451 := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, w800331 h.w085426 G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  w006465 x hx := by
    obtain ⟨e, he⟩ := D.w006465 _ (h.w963725 hx)
    refine ⟨e * h.c⁻¹, h.v509008 ?_⟩
    have := (w334243 h.ha (e * h.c⁻¹) (v644959 h.F x)).trans (congrArg _ (h.w415429 hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (w129489 h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.w812688 hx, fun y => z ((w914551 h.b x G).symm.trans y)⟩
theorem w619158 (c : D.w254213) : h.w996675.w254213 := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu w573381 => ?_⟩
  · exact (w800331 h.w925231 G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (w129489 h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (v644959 h.a x)) := fun j =>
    congrFun (w404763 h.w925231 x) j ▸ w091946 (h.hb j) (v644959 h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => w091946 (h.ha j) x) (c.2 L (v644959 h.a x) (le_antisymm (fun G g => ?_)
    (h.w714033 e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (w573381 O o).trans (Finset.sup_le fun j _ => w660917 o (s j)))
  · exact w800331 h.w085426 G ▸ (h.hI _).1 (e.le ((w914551 h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (v644959 h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end w635560

theorem v957874 (D : w704127 σ) (a b : Fin (D.M + 1) → w387038 D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (w085426 : ∀ j, bind₁ b (a j) = X j) (w925231 : ∀ j, bind₁ a (b j) = X j)
    (w425014 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, w816339 (x j)) → ∀ j, w816339 (v644959 a x j))
    (w744003 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, w816339 (x j)) → ∀ j, w816339 (v644959 b x j)) : ∃ h : w635560 D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, w085426, w925231, w425014, w744003, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => w129489 ha (by
    have := (hb j).aeval D.F (w169362 D.tov930451)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [w800331 w085426, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end w740347.v514832
