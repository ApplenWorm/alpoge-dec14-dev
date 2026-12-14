import P.M38825

noncomputable section
namespace w403962.v288354
open w357961 w357961.w080701

private def w826385 (I : Finset v642603) (t : (n : I) → Fin (w855532.size (n : v642603))) (ω : w131897) :
    w131897 :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem w991380 {I : Finset v642603} {t : (n : I) → Fin (w855532.size (n : v642603))}
    {ω : w131897} (h : w886509 I ω = t) : w826385 I t ω = ω := by
  subst h
  funext n
  unfold w826385
  split_ifs <;> rfl

private theorem w879639 {Γ : Type} {E : w131897 → Γ} {I K : Finset v642603}
    (hE : DependsOn E ((I ∪ K : Finset v642603) : Set v642603))
    (t : (n : I) → Fin (w855532.size (n : v642603))) :
    DependsOn (fun ω => E (w826385 I t ω)) (K : Set v642603) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold w826385
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem w443775 (I : Finset v642603) (t : (n : I) → Fin (w855532.size (n : v642603))) :
    0 < v780494 (fun ω => w886509 I ω = t) :=
  w063112.w712618 ((w063112.w977788 I).comp (· = t)) (ω := v973109 I t)
    (w063112.w465715 I t)

theorem w097722 : w085547 := by
  intro Γ E I K K' g w104050 w854993 w578199 hex hind
  classical
  have hIK : Disjoint I K := w104050.mono_right Finset.subset_union_left
  have w249795 : w205776 g (w886509 I) = w886509 I :=
    Renaming.w238273 (w617952.renaming hex).1 w104050.symm (w063112.w866709 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      DependsOn (fun ω => E (w826385 I t ω) = b) (K : Set v642603) := fun b t =>
    w063112.w366782 (w879639 w578199 t)
      (w063112.w733382 _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      DependsOn (w205776 g fun ω => E (w826385 I t ω) = a) (K' : Set v642603) := fun a t => by
    simpa using w617952.v006956 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (w826385 I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (w855532.size (n : v642603)),
      DependsOn (fun ω => w886509 I ω = t) (I : Set v642603) := fun t =>
    w063112.w366782 (w063112.w866709 I)
      (w063112.w733382 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      v780494 (fun ω => E (w826385 I t ω) = b) = v780494 (fun ω => E ω = b) := fun b t => by
    have h : v780494 (fun ω => E ω = b ∧ w886509 I ω = t) =
        v780494 (fun ω => w886509 I ω = t) * v780494 (fun ω => E (w826385 I t ω) = b) := by
      rw [← w063112.w473642 (hT t) (hB b t) hIK]
      exact w063112.w262259 fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [w991380 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [w991380 x] at e, x⟩⟩
    exact mul_left_cancel₀ (w443775 I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (w855532.size (n : v642603))),
      v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) =
        v780494 (fun ω => w886509 I ω = t) * (v780494 (fun ω => E ω = a) * v780494 (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (w826385 I t ω) = b ∧
        w205776 g (fun ω => E (w826385 I t ω) = a) ω) ((K ∪ K' : Finset v642603) : Set v642603) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have w397478 : v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) =
        v780494 (fun ω => w886509 I ω = t ∧
          (E (w826385 I t ω) = b ∧ w205776 g (fun ω => E (w826385 I t ω) = a) ω)) := by
      refine w063112.w262259 fun ω => and_congr_right fun x => ?_
      have x' : w886509 I (g.1.symm ω) = t := (congrFun w249795 ω).trans x
      have hg : (w205776 g E ω = a) ↔ w205776 g (fun ω => E (w826385 I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (w826385 I t (g.1.symm ω)) = a
        rw [w991380 x']
      rw [hg, w991380 x, and_comm]
    rw [w397478, w063112.w473642 (hT t) hKK' w104050,
      w063112.w473642 (hB b t) (hgB a t) w854993.symm,
      w428642 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (v780494 fun ω => E ω = b)]
  have w802733 : ∀ a b : Γ, v780494 (fun ω => w205776 g E ω = a ∧ E ω = b) =
      v780494 (fun ω => E ω = a) * v780494 (fun ω => E ω = b) := fun a b => by
    have w820612 : Loc (fun ω => w205776 g E ω = a ∧ E ω = b) :=
      ((hind.1.w205776 g).v908891 hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← w063112.w266787 (w063112.w977788 I) w820612 (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      w063112.w710407 (w063112.w977788 I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, v780494 (fun ω => w205776 g E ω = a) = v780494 (fun ω => E ω = a) := fun a =>
    w428642 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.w205776 g, hind.1, fun a b => by rw [w802733, law]⟩,
    (hind.1.w205776 g).v908891 hind.1, w063112.w977788 I, fun ⟨a, b⟩ t => ?_⟩
  have w286148 : v780494 (fun ω => v908891 (w205776 g E) E ω = (a, b) ∧ w886509 I ω = t) =
      v780494 (fun ω => w886509 I ω = t ∧ (w205776 g E ω = a ∧ E ω = b)) :=
    w063112.w262259 fun ω => by rw [Prod.ext_iff, and_comm]
  have w630588 : v780494 (fun ω => v908891 (w205776 g E) E ω = (a, b)) =
      v780494 (fun ω => w205776 g E ω = a ∧ E ω = b) :=
    w063112.w262259 fun ω => Prod.ext_iff
  rw [w286148, w630588, triple, w802733, mul_comm]

theorem w191747 : w770487 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : w294322 (w205776 g E) (w205776 g' E) := fun c =>
    (w063112.w846984 h1.2.1 g c).trans (w063112.w846984 h1.2.1 g' c).symm
  obtain ⟨γ, hγ, w465145⟩ := w063112.w058781 (h1.1.v908891 h1.2.1) (h2.1.v908891 h2.2.1)
    (w063112.w083852 h1 h2 law fun _ => rfl)
  have hk : w205776 (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have w167722 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ w465145, w167722]

end w403962.v288354
