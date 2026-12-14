import P.M18148
import P.M46928

set_option autoImplicit false
noncomputable section
namespace w675311
open Set w341306

theorem w802322 : v119115 → w429500 → w133071 → w011356 → w613649 := by
  intro _ w040329 w942729 w525304 k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := w040329 k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => w083158.w995028 j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let w721339 : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have w374330 : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => w083158.v959090 (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let w719653 : Fin p → Derivation ℂ A' A' := fun c => w083158.w620833 A' (δ' c) (w374330 c)
  have _i := hr.w348245
  have hr' : w774392 (fun i => (w721339 (τ i) : L)) δ' (fun i => (w721339 (y i) : L)) A' :=
    ⟨rfl, w083158.w348245 j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, w374330⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp w721339, fun c =>
    (congrArg φ (Subtype.ext (hj c) : w721339 (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, w624511⟩ := w942729 k ℂ A A' J J' σ p u u' θ ϑ ν w721339 δ w719653 G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := w525304 L p m A' (fun i => w721339 (τ i)) δ' w719653 (fun i => w721339 (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (w910061 w721339 G) (w910061 w721339 G') (P.w910061 w721339) (fun h => (M h).map w721339) (fun h => w721339 ∘ a h) (fun h => w721339 (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => w624511 _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map w721339⟩
  have on : ∀ i, ((v122109 (fun i => w721339 (τ i)) i : A') : L) = j (v122109 τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have w277002 : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((w083158.w117370 O).2
      ⟨(map_ne_zero j).2 w277002, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map w721339 (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * w668941 π' (fun (t : Fin n) c => (((M h₀).map w721339 (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, w668941, w083158.w214692] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := w083158.v891008 j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha w573381 i I => ?_⟩
  obtain ⟨O', ho', cm, w648733⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (w083158.w117370 O).1 w573381
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((w083158.w117370 O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine w648733 q c (fun l => (v122109 τ i : A) * w668941 (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact w083158.w184296 j c x (v122109 τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end w675311
