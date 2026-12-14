module
public import P.M53790

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem w104209 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem w900793 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 b P) : v992012 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem w702187 (o : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) :
    w415910 g (w874278 g M o) = w918602 g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem w121386 {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : w681483 s M k u)
    (f : Frame g M) {F : w034115 g} (hF : ∀ x : w144373 g, F.1 x = x.1 none ^ k * u (w144437 x.1)) :
    w854558 s (fun i => w415910 g (w131093 M (f i))) (w837711 g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have w573381 : (fun o : Option (Option (w574215 g)) =>
      o.elim (w837711 g F) fun i => w415910 g (w131093 M (f i))) =
      fun o => w837711 g (o.elim F fun i => w252331 M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [w573381, ← w104209 (w837711 g)]
  convert map_zero (w837711 g)
  refine Subtype.ext (funext fun x => ?_)
  change w439130.w056416.w999892.v080867 x (aeval _ P) = 0
  rw [w104209]
  convert hP (x.1 none, w144437 x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact w025360 M (f i) x

theorem w679110 (hR : w031002 g M s) (f : Frame g M)
    (o : w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) :
    w854558 s (fun i => w415910 g (w131093 M (f i))) (w918602 g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact w121386 (h1 a) f fun x => (w025360 M a x).trans (by rw [pow_one])
  · exact w121386 (h2 f') f (w629404 M f')
  · exact w121386 (h3 E) f (w556697 M E)

private def w880054 (g : ℕ) :
    Option (w574215 g) ⊕ Fin (g + 2) → Option (Option (w574215 g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (w574215 g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem w872112 : Function.Injective (w880054 g) := by
  rintro (i | j) (i' | j') h
  · simpa [w880054] using h
  · induction j' using Fin.lastCases <;> simp [w880054] at h
  · induction j using Fin.lastCases <;> simp [w880054] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [w880054]

theorem w199340 (hR : w031002 g M s) (f : Frame g M) (c : Fin (g + 1) → w935068 g M)
    (a : w935068 g M) :
    w854558 s (Sum.elim (fun i => w415910 g (w131093 M (f i))) fun j => w907575 M (c j))
      (w907575 M a) := by
  set c' : Fin (g + 2) → w935068 g M := Fin.snoc (α := fun _ => w935068 g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (w880054 g) P, fun h => hP0 (rename_injective _ w872112 (by rw [h, map_zero])),
    w900793 w872112 hPb, ?_⟩
  let W : Option (w574215 g) ⊕ Fin (g + 2) → w722280 g :=
    Sum.elim (fun i => w874333 g (w252331 M (f i))) fun j => w456002 M (c' j)
  have w573381 : (fun o : Option (Option (w574215 g) ⊕ Fin (g + 1)) => o.elim (w907575 M a)
      (Sum.elim (fun i => w415910 g (w131093 M (f i))) fun j => w907575 M (c j))) ∘
      w880054 g = fun i => algebraMap (w722280 g) (w660187 g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [w880054, W, hc', w907575]
      | cast j => simp [w880054, W, hc', w907575]
  rw [aeval_rename, w573381, ← w104209 (algebraMap (w722280 g) (w660187 g))]
  convert map_zero (algebraMap (w722280 g) (w660187 g))
  refine Subtype.ext (funext fun x => ?_)
  change w439130.w056416.w999892.v080867 x (aeval W P) = 0
  rw [w104209]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), w144437 (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact w025360 M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * w970752 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, w639509, one_smul]

end w439130.w611278.w808686
