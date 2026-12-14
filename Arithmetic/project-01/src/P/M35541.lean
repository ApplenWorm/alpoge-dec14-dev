import Mathlib
import P.M05346
import P.M04783
import P.M93656

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w902030.w682469

open Filter w598703 w099071 MvPolynomial
open w211692.Z (hyp w964983 w091487 w812202)

noncomputable section

section Rank

variable {C F : Type} [Field C] [Field F] [Algebra C F]

def w190958 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) : IntermediateField C F :=
  (algebraicClosure (IntermediateField.adjoin C S) F).restrictScalars C

theorem w172242 {S : Set F} {a : F} : a ∈ w190958 C S ↔ IsAlgebraic (IntermediateField.adjoin C S) a :=
  mem_algebraicClosure_iff

theorem w776228 (S : Set F) : (w190958 C S : Set F) = (AlgebraicIndependent.matroid C F).closure S :=
  Set.ext fun a => w172242.trans (w211692.S.w156001.v816072 S a).symm

theorem w768784 (S : Set F) : S ⊆ w190958 C S := by
  rw [w776228]
  exact (AlgebraicIndependent.matroid C F).subset_closure S (Set.subset_univ S)

theorem w414177 {S S' : Set F} (h : S' ⊆ w190958 C S) : w190958 C S' ≤ w190958 C S := by
  intro a ha
  have ha' : a ∈ (w190958 C S' : Set F) := ha
  change a ∈ (w190958 C S : Set F)
  rw [w776228] at h ha' ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h ha'

theorem w451799 {S : Set F} {a : F} {r : ℕ} (hr : 0 < r) (h : a ^ r ∈ w190958 C S) : a ∈ w190958 C S :=
  w172242.2 ((w172242.1 h).of_pow hr)

theorem w620714 {K : IntermediateField C F} {f p q : F} (hp : p ∈ K) (hq : q ∈ K) (w190203 : q ≠ 0)
    (h : f * q = p) : f ∈ K := by
  rw [eq_div_of_mul_eq w190203 h]
  exact K.div_mem hp hq

theorem w658368 {ι κ : Type} [Fintype κ] (x : ι → F) (g : κ → F) (h : ∀ i, x i ∈ w190958 C (Set.range g)) :
    w627172 C x ≤ Fintype.card κ := by
  have h1 : Set.range x ⊆ (AlgebraicIndependent.matroid C F).closure (Set.range g) := by
    rw [← w776228]
    exact Set.range_subset_iff.2 h
  have h2 : w211692.v857391 C (Set.range x) ≤ (Fintype.card κ : ℕ∞) :=
    (((AlgebraicIndependent.matroid C F).eRk_mono h1).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans ((Matroid.eRk_le_encard _ _).trans (by
        rw [← Set.image_univ]
        exact (Set.encard_image_le _ _).trans (by simp)))
  exact ENat.toNat_le_of_le_natCast h2

theorem w533814 {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → F) (f : κ → ι)
    (h : AlgebraicIndependent C fun k => x (f k)) : Fintype.card κ ≤ w627172 C x := by
  have h1 : (AlgebraicIndependent.matroid C F).Indep (Set.range fun k => x (f k)) := h.to_subtype_range
  have h2 : (Fintype.card κ : ℕ∞) ≤ w211692.v857391 C (Set.range x) := by
    refine le_trans (le_of_eq ?_) (h1.encard_le_eRk_of_subset (Set.range_subset_iff.2 fun k => ⟨f k, rfl⟩))
    rw [← Set.image_univ, h.injective.encard_image]
    simp
  have h3 : w211692.v857391 C (Set.range x) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne (Matroid.eRk_le_encard _ _)
  simpa [w627172] using ENat.toNat_le_toNat h2 h3

theorem w121534 {ι : Type} [Fintype ι] (x : ι → F) {i : ι} (h : ¬ IsAlgebraic C (x i)) : 0 < w627172 C x := by
  have := w533814 x (fun _ : Unit => i) ((algebraicIndependent_singleton_iff ()).2 h)
  rwa [Fintype.card_unit] at this

theorem w712067 (h4 : w529457) {C' F' ι κ : Type} [Field C'] [Field F'] [Algebra C' F'] [Fintype ι] [Fintype κ]
    (φ : C →+* C') (x : ι → F) (y : ι → F') (f : κ → ι)
    (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    w627172 C' (fun k => y (f k)) ≤ w627172 C x := by
  obtain ⟨I, hI, hind, -⟩ := h4.2.2.2 C' F' κ fun k => y (f k)
  rw [← hI, ← Fintype.card_coe]
  refine w533814 x (fun i : I => f i) (algebraicIndependent_iff.2 fun G hG => ?_)
  have h1 := h (rename (fun i : I => f i) G) (by rwa [aeval_rename])
  rw [eval₂_rename, ← eval₂_map] at h1
  exact map_injective φ φ.injective ((algebraicIndependent_iff.1 hind _ h1).trans (map_zero _).symm)

theorem v049468 {ι : Type} (d : ι → F)
    (h : ∀ e e', ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![d e, d e'] H = 0) :
    ∃ δ : F, ∀ e, d e ∈ w190958 C {δ} := by
  by_cases h0 : ∀ e, IsAlgebraic C (d e)
  · exact ⟨0, fun e => w172242.2 ((h0 e).tower_top _)⟩
  push Not at h0
  obtain ⟨e0, he0⟩ := h0
  refine ⟨d e0, fun e => ?_⟩
  by_contra he
  obtain ⟨H, hH, hz⟩ := h e e0
  have h1 : AlgebraicIndependent C fun _ : Fin 1 => d e0 := (algebraicIndependent_singleton_iff 0).2 he0
  have h2 : Transcendental (Algebra.adjoin C (Set.range fun _ : Fin 1 => d e0)) (d e) := by
    rw [Set.range_const]
    exact fun h3 => he (w172242.2 (IntermediateField.isAlgebraic_adjoin_iff.2 h3))
  have h3 := (AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩).comp (finSuccEquiv 1) (finSuccEquiv 1).injective
  have h4 : ((fun o : Option (Fin 1) => o.elim (d e) fun _ => d e0) ∘ finSuccEquiv 1) = ![d e, d e0] := by
    funext i
    fin_cases i <;> rfl
  rw [h4] at h3
  exact hH (algebraicIndependent_iff.1 h3 H hz)

end Rank

section Ultra

theorem w462592 {C σ : Type} [Field C] (G : MvPolynomial σ (w211692.Z.v895175 C)) : ∃ w141995 : ℕ → MvPolynomial σ C,
    ∀ (F : Type) [Field F] (φ : C →+* F) (y : ℕ → σ → F),
      eval₂ (w812202 φ) (v512875 y) G = Germ.ofFun fun m => eval₂ φ (y m) (w141995 m) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    induction a using Germ.inductionOn with
    | _ c => exact ⟨fun m => MvPolynomial.C (c m), fun F _ φ y => by simp only [eval₂_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨fun m => p' m + q' m, fun F _ φ y => by simp only [eval₂_add, hp, hq]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨fun m => p' m * X i, fun F _ φ y => by simp only [eval₂_mul, eval₂_X, hp]; rfl⟩

theorem w717389 {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) :
    (w812202 g).comp (w812202 f) = w812202 (g.comp f) :=
  RingHom.ext fun a => Germ.inductionOn a fun _ => rfl

variable {C C' F F' : Type} [Field C] [Field C'] [Field F] [Field F'] [Algebra C F] [Algebra C' F']

theorem w597950 (h4 : w529457) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ℕ → ι → F) (y : ℕ → ι → F')
    (f : κ → ι) (h : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι C, aeval (x m) G = 0 →
      eval₂ ((algebraMap C' F').comp φ) (y m) G = 0) : w726142 C' (fun m k => y m (f k)) ≤ w726142 C x := by
  let _ := w411358 C F
  let _ := w411358 C' F'
  refine w712067 h4 (w812202 φ) (v512875 x) (v512875 y) f fun G hG => ?_
  obtain ⟨w141995, w723505⟩ := w462592 G
  have h1 : eval₂ (w812202 (algebraMap C F)) (v512875 x) G = 0 := hG
  change eval₂ ((w812202 (algebraMap C' F')).comp (w812202 φ)) (v512875 y) G = 0
  rw [w723505] at h1
  rw [w717389, w723505]
  refine (w211692.Z.w298237.w121173 _).2 ?_
  filter_upwards [h, (w211692.Z.w298237.w121173 _).1 h1] with m h2 h3
  exact h2 _ h3

def w220534 (F : Type) [Field F] : F →+* w211692.Z.v895175 F := (Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F)

theorem w669991 (h4 : w529457) {ι κ : Type} [Fintype ι] [Fintype κ] (φ : C →+* C') (x : ι → F) (y : ι → F')
    (f : κ → ι) (h : ∀ G : MvPolynomial ι C, aeval x G = 0 → eval₂ ((algebraMap C' F').comp φ) y G = 0) :
    w726142 C' (fun (_ : ℕ) k => y (f k)) ≤ w627172 C x := by
  let _ := w411358 C' F'
  refine w712067 h4 ((w220534 C').comp φ) x (fun i => w220534 F' (y i)) f fun G hG => ?_
  have h1 := congrArg (w220534 F') (h G hG)
  rw [map_zero, eval₂_comp_left] at h1
  exact h1

def w046834 (C : Type) {A κ : Type} [Field C] [CommRing A] [Algebra C A] (g : κ → A) (f : A) : Prop :=
  ∃ p ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g),
    ∃ q ∈ Submodule.span C (Set.range fun o : Option κ => o.elim 1 g), q ≠ 0 ∧ f * q = p

theorem w340352 {A ι κ : Type} [CommRing A] [Algebra C A] [Fintype κ] (ψ : A →ₐ[C] F) (hψ : Function.Injective ψ)
    (g : ℕ → κ → A) (f : ℕ → ι → A) (h : ∀ i, ∀ᶠ m in hyp, w046834 C (g m) (f m i)) :
    w726142 C (fun m i => ψ (f m i)) ≤ Fintype.card κ := by
  let _ := w411358 C F
  refine w658368 _ (v512875 fun m k => ψ (g m k)) fun i => ?_
  have w745081 : ∀ c : ℕ → Option κ → C, (Germ.ofFun fun m => ψ (∑ o, c m o • Option.elim o 1 (g m)) : w211692.Z.v895175 F) ∈
      w190958 (w211692.Z.v895175 C) (Set.range (v512875 fun m k => ψ (g m k))) := fun c => by
    have he : (fun m => ψ (∑ o, c m o • Option.elim o 1 (g m))) =
        ∑ o, (fun m => algebraMap C F (c m o)) * fun m => ψ (Option.elim o 1 (g m)) := by
      funext m
      simp [Algebra.smul_def]
    change Germ.coeRingHom hyp _ ∈ _
    rw [he, map_sum]
    refine sum_mem fun o _ => ?_
    rw [map_mul]
    refine mul_mem ((w190958 _ _).algebraMap_mem (Germ.ofFun fun m => c m o)) ?_
    cases o with
    | none =>
      simp only [Option.elim_none, map_one]
      exact one_mem _
    | some k => exact w768784 _ ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := w211692.Z.w298237.w421511 (β := (Option κ → C) × (Option κ → C))
    (Q := fun m c => ∑ o, c.2 o • Option.elim o 1 (g m) ≠ 0 ∧
      f m i * ∑ o, c.2 o • Option.elim o 1 (g m) = ∑ o, c.1 o • Option.elim o 1 (g m)) ((h i).mono (by
    rintro m ⟨p, hp, q, hq, h0, h1⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hp
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hq
    exact ⟨(a, b), h0, h1⟩))
  refine w620714 (w745081 fun m => (c m).1) (w745081 fun m => (c m).2) (fun h0 => ?_) ?_
  · obtain ⟨m, h1, h2⟩ := (hc.and ((w211692.Z.w298237.w121173 _).1 h0)).exists
    exact h1.1 (hψ (h2.trans (map_zero ψ).symm))
  · refine Germ.coe_eq.2 (hc.mono fun m hm => ?_)
    exact (map_mul ψ _ _).symm.trans (congrArg ψ hm.2)

end Ultra

section Lattice

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w264918 (h2 : w643057) (B L : Submodule ℤ (ι → ℤ)) {κ : Type} [Fintype κ] (a : κ → ι → ℤ)
    (h : ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) :
    ∃ T : Finset κ, w758239 (B ⊔ L) ≤ T.card + w758239 B ∧
      ∀ lam : T → ℤ, (fun j => ∑ l, lam l * a l j) ∈ B → lam = 0 := by
  classical
  obtain ⟨T, hT, hind⟩ := (h2 ι B L).2.2.2.2.2 κ a h
  refine ⟨T, hT, fun lam w605702 => funext fun l => ?_⟩
  have := hind ℚ (fun k => if hk : k ∈ T then (lam ⟨k, hk⟩ : ℚ) else 0) (Submodule.subset_span ⟨_, w605702, by
    funext j
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    simp⟩) l l.2
  simpa using this

theorem w777993 (h2 : w643057) (n1 : w966260) (B : Submodule ℤ (ι → ℤ)) : ∃ (E : Finset ι) (r : ℕ), 0 < r ∧
    E.card + w758239 B = Fintype.card ι ∧
      ∀ j, ∃ v : ι → ℤ, (∀ i, i ∉ E → v i = 0) ∧ Pi.single j (r : ℤ) - v ∈ B := by
  obtain ⟨E, hE, hsup⟩ := (h2 ι B B).2.2.1
  have h1 := n1 ι (fun i => i ∈ E) (fun i k => i = k) eq_equivalence fun _ _ h => h ▸ id
  have hmem : ∀ v ∈ w234207 E, ∀ i, i ∉ E → v i = 0 := fun v w573381 i hi => by
    have := (h1.1 v).1 w573381 i hi
    rwa [Finset.sum_eq_single_of_mem i (by simp) fun k hk hki => absurd (by simpa using hk) (Ne.symm hki)] at this
  have hbot : B ⊓ w234207 E = ⊥ := eq_bot_iff.2 fun v w573381 => hsup v w573381.1 (hmem v w573381.2)
  have hrk := (h2 ι B (w234207 E)).1
  rw [hbot, (h1.2.2.2.2 E).1, show w758239 (⊥ : Submodule ℤ (ι → ℤ)) = 0 from finrank_bot _ _] at hrk
  obtain ⟨r, hr, w264725⟩ := (h2 ι (B ⊔ w234207 E) B).2.2.2.1 (by omega)
  refine ⟨E, r, hr, hE, fun j => ?_⟩
  obtain ⟨b, hb, v, w573381, hbv⟩ := Submodule.mem_sup.1 (w264725 (Pi.single j 1))
  refine ⟨v, hmem v w573381, ?_⟩
  rw [← Pi.single_smul, smul_eq_mul, mul_one] at hbv
  rwa [← hbv, add_sub_cancel_right]

end Lattice

theorem w677659 (w570428 : v461021) {α : Type} (x : α → ℂ) : Equivalence fun i k => ∃ N, w528275 N (x i) (x k) :=
  ⟨fun i => ⟨1, w570428.1 (x i)⟩, fun ⟨N, h⟩ => ⟨N, (w570428.2.1 N _ _ h).1⟩, fun ⟨N, h⟩ ⟨M, h'⟩ =>
    (w570428.2.2.1 N M _ _ _ h h').imp fun _ h => h.2⟩

theorem w984474 (u : ℂ) : IsAlgebraic ℚ u ↔ ∃ c : w340002, algebraMap w340002 ℂ c = u :=
  ⟨fun h => ⟨⟨u, mem_algebraicClosure_iff.2 h⟩, rfl⟩, fun ⟨c, h⟩ => h ▸ mem_algebraicClosure_iff.1 c.2⟩

def w856972 : w964983 →ₐ[ℂ] w902096 := IsScalarTower.toAlgHom ℂ w964983 w902096

theorem w596078 : Function.Injective w856972 := IsFractionRing.injective w964983 w902096

def w588466 (s : w091487) : w964983 →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : w091487 => ℂ) s).comp w964983.val

theorem w813838 {f g : w964983} (h : ∀ s, w588466 s f = w588466 s g) : f = g := Subtype.ext (funext h)

theorem w971400 {f : w964983} : w779472 f ↔ ∃ c, algebraMap ℂ w964983 c = f :=
  exists_congr fun _ => ⟨fun h => w813838 fun s => (h s).symm, fun h _ => h ▸ rfl⟩

theorem w551048 {σ : Type} (f : σ → w964983) (G : MvPolynomial σ w340002) (s : w091487) :
    w588466 s (eval₂ ((algebraMap ℂ w964983).comp (algebraMap w340002 ℂ)) f G) = aeval (fun i => (f i : w091487 → ℂ) s) G :=
  eval₂_comp_left (w588466 s : w964983 →+* ℂ) _ f G

theorem w110298 {σ : Type} (f : σ → w964983) (G : MvPolynomial σ w340002)
    (h : ∀ s : w091487, aeval (fun i => (f i : w091487 → ℂ) s) G = 0) :
    eval₂ ((algebraMap ℂ w902096).comp (algebraMap w340002 ℂ)) (toM f) G = 0 := by
  have h1 : eval₂ ((algebraMap ℂ w964983).comp (algebraMap w340002 ℂ)) f G = 0 :=
    w813838 fun s => by rw [w551048, h s, map_zero]
  have h2 := congrArg (algebraMap w964983 w902096) h1
  rwa [map_zero, eval₂_comp_left, ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2

end

end w902030.w682469
