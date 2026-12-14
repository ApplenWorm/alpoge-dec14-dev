import P.M64945

open scoped BigOperators
noncomputable section
namespace w439130.E.v234420.w727035.Indep
open w357961 w357961.w080701 w439130.E.v234420

def w700363 (I : Finset v642603) (t : (n : I) → Fin (w855532.size (n : v642603))) (ω : w131897) : w131897 :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem w240456 (I : Finset v642603) (ω : w131897) : w700363 I (w886509 I ω) ω = ω :=
  funext fun n => by
    unfold w700363
    split_ifs with h
    · rfl
    · rfl

theorem w097944 {I : Finset v642603} {t : (n : I) → Fin (w855532.size (n : v642603))} {ω : w131897}
    (h : w886509 I ω = t) :
    w700363 I t ω = ω := h ▸ w240456 I ω

theorem w407577 {Γ : Type} {E : w131897 → Γ} {I K : Finset v642603}
    (hE : DependsOn E ((I ∪ K : Finset v642603) : Set v642603))
    (t : (n : I) → Fin (w855532.size (n : v642603))) :
    DependsOn (fun ω => E (w700363 I t ω)) (K : Set v642603) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold w700363
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem w812446 (I : Finset v642603) (t : (n : I) → Fin (w855532.size (n : v642603))) :
    0 < v780494 (fun ω => w886509 I ω = t) :=
  w063112.w712618 ((w063112.w977788 I).comp (· = t)) (ω := v973109 I t)
      (w063112.w465715 I t)

theorem w536221 : w832501 := by
  intro Γ E I K K' g w104050 w854993 w578199 hex hind
  classical
  have hIK : Disjoint I K := w104050.mono_right Finset.subset_union_left
  have w393345 : w205776 g (w886509 I) = w886509 I :=
    w080701.Renaming.w238273 (w080701.w617952.renaming hex).1 w104050.symm
        (w063112.w866709 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      DependsOn (fun ω => E (w700363 I t ω) = b) (K : Set v642603) := fun b t =>
    w063112.w366782 (w407577 w578199 t) (w063112.w733382 _ (· = b))
  have w847921 : ∀ (a : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      DependsOn (w205776 g fun ω => E (w700363 I t ω) = a) (K' : Set v642603) := fun a t => by
    have := w080701.w617952.v006956 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (w700363 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have w178899 : ∀ t : (n : I) → Fin (w855532.size (n : v642603)),
      DependsOn (fun ω => w886509 I ω = t) (I : Set v642603) := fun t =>
    w063112.w366782 (w063112.w866709 I)
        (w063112.w733382 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      v780494 (fun ω => E (w700363 I t ω) = b) = v780494 (fun ω => E ω = b) := fun b t => by
    have h1 : v780494 (fun ω => E ω = b ∧ w886509 I ω = t) =
        v780494 (fun ω => E ω = b) * v780494 (fun ω => w886509 I ω = t) :=
      hind.2.2 b t
    have h2 : v780494 (fun ω => E ω = b ∧ w886509 I ω = t) =
        v780494 (fun ω => w886509 I ω = t) * v780494 (fun ω => E (w700363 I t ω) = b) := by
      rw [← w063112.w473642 (w178899 t) (hB b t) hIK]
      exact w063112.w262259 fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [w097944 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [w097944 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (w812446 I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) =
        v780494 (fun ω => w886509 I ω = t) * (v780494 (fun ω => E ω = a) * v780494 (fun ω => E ω = b)) :=
                 fun a b t => by
    have w437204 : DependsOn (fun ω => E (w700363 I t ω) = b ∧ w205776 g (fun ω => E (w700363 I t ω) = a) ω)
        ((K ∪ K' : Finset v642603) : Set v642603) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (w847921 a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) =
        v780494 (fun ω => w886509 I ω = t ∧ (E (w700363 I t ω) = b ∧ w205776 g (fun ω => E (w700363 I t ω) = a) ω)) := by
      refine w063112.w262259 fun ω => and_congr_right fun x => ?_
      have x' : w886509 I (g.1.symm ω) = t := (congrFun w393345 ω).trans x
      have s1 : (w205776 g E ω = a) ↔ w205776 g (fun ω => E (w700363 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (w700363 I t (g.1.symm ω)) = a
        rw [w097944 x']
      rw [s1, w097944 x, and_comm]
    rw [e1, w063112.w473642 (w178899 t) w437204 w104050,
      w063112.w473642 (hB b t) (w847921 a t) w854993.symm,
      w428642 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (v780494 fun ω => E ω = b)]
  have w820612 : ∀ a b : Γ, Loc (fun ω => w205776 g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.w205776 g).v908891 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have w802733 : ∀ a b : Γ, v780494 (fun ω => w205776 g E ω = a ∧ E ω = b) =
      v780494 (fun ω => E ω = a) * v780494 (fun ω => E ω = b) := fun a b => by
    rw [← w063112.w266787 (w063112.w977788 I) (w820612 a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      w063112.w710407 (w063112.w977788 I) fun _ => Finset.mem_univ _, one_mul]
  have w605533 : ∀ a : Γ, v780494 (fun ω => w205776 g E ω = a) = v780494 (fun ω => E ω = a) := fun a =>
    w428642 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.w205776 g, hind.1, fun a b => by rw [w802733, w605533]⟩,
    (hind.1.w205776 g).v908891 hind.1, w063112.w977788 I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : v780494 (fun ω => w080701.v908891 (w205776 g E) E ω = (a, b) ∧ w886509 I ω = t) =
      v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) :=
    w063112.w262259 fun ω => by rw [Prod.ext_iff, and_comm]
  have w694113 : v780494 (fun ω => w080701.v908891 (w205776 g E) E ω = (a, b)) =
      v780494 (fun ω => w205776 g E ω = a ∧ E ω = b) :=
    w063112.w262259 fun ω => Prod.ext_iff
  rw [e2, w694113, triple, w802733, mul_comm]

theorem w310063 : w487066 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : w294322 (w205776 g E) (w205776 g' E) := fun c =>
    (w063112.w846984 h1.2.1 g c).trans (w063112.w846984 h1.2.1 g' c).symm
  obtain ⟨γ, w591162, w884442⟩ := w063112.w058781 (h1.1.v908891 h1.2.1) (h2.1.v908891 h2.2.1)
    (w063112.w083852 h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ w884442
  have hk : w205776 (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun w591162 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have w167722 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, w167722]

theorem w485351 : w745995 := fun _ _ => w536221

theorem w918402 : w945674 := fun _ _ => w310063

end w439130.E.v234420.w727035.Indep
