import P.M91874
import P.M01430
import P.M67289

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open w341306 w341306.w776185
namespace w675311.w776185

theorem w565912 : w623878 → w676653 → w750898 → v786130 := by
  intro C op w138154 n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, w138154⟩ := w138154 n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, w557745⟩ := C.w655658 n V G Z K
  obtain ⟨-, t2, w823203, -⟩ := C.w033410 n V G Z
  obtain ⟨-, w838305, w862646, -⟩ := C.w033410 n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, w731638, -, -, w393090⟩ := C.G2 n V G
  obtain ⟨m1, -, w066881⟩ := (C.w399263 K.S K.P ((C.w254642 n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.w199037 (by simp)
  have w942729 : ∀ {Y : w990568 n} {c : w289150 n Y.M}, w660551 c → w091285 c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : w289150 n Z.M, w660551 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (w942729 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (w942729 hc) hx).1.symm))
  have w041592 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, w608761 f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.w160042 _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have w652651 : ∀ {c c' z}, Pair ψ c c' z → v807956 ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), v807956 ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((v511422 (toP c' (v807956 ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (v807956 ψ c c') y) (G.w745287 A c' (v807956 ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (w138154 c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, w645109 ν) → ContDiffAt ℝ ∞ (fun y => G.w745287 (G.w554305 k) c' y G.top) (v807956 ψ c c' (c z)) ∧
      G.w317159 (fun y => G.w745287 (G.w554305 k) c' y G.top) (v807956 ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [w652651 h]
    exact ((w138154 c c' z h).2.2.2 k p).self_of_nhds
  have w537118 : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, w645109 ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.w554305 k (ψ z)) ∧ K.P.w199037 s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.w554305 k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, w942729 h.1, h.2.2.1, (w556393.w942729 w731638 ((w041592 _ _ _ h1).restrict_scalars ℝ) ((w041592 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.w554305 k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(w557745 c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((v575289.w632751 G ((ev h).mono fun y q => q.2 _ (G.w554305 k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.w774718 n V G Z K _ it).1.trans (funext fun z => ?_), (C.w774718 n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (v797047 ψ z) G.top
    rw [(w393090 _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, w624511⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', w886459, w407511⟩ := w537118 (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, w645109 ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : w371575 ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : w289150 n Z.M, w660551 c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.w136914 (w x) * G.w554305 (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.w317159 (G.rep (G.over ψ F fun x => G.w136914 (w x) * G.w554305 (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.w076561 μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← w652651 o] at d
      obtain ⟨w456038, w475049⟩ := (op _ W (fun y => w255332 c' (v807956 ψ c c' y) (w (c.symm y))) W' _ _ _ (w138154 c c' z o).1 (w138154 c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.w136914 (w x) * G.w554305 (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((v511422 (toP c' (v807956 ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (v807956 ψ c c') y) (G.w136914 (w255332 c' (v807956 ψ c c' y) (w (c.symm y))) (G.w745287 (G.w554305 (l.map Prod.snd)) c' (v807956 ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.w136914 (w (c.symm y))) * G.w554305 (l.map Prod.snd)) rfl, ((w838305 c' (w942729 u'.1) _ q.1).1 _).2.2, (w862646 c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨w087246, w105579⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, w456038.congr_of_eventuallyEq e, (v575289.w632751 G e).trans (w475049.trans ?_)⟩
      rw [show K.ι (K.w076561 μ s) = fun x => G.w076561 (μ x) (K.ι s x) from funext (a1 s), ((t2 c (w942729 u.1) _ m).1 fun x => G.w076561 (μ x)).2.1, ((w823203 c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (v575289.w342984 G u.2.2.self_of_nhds.2).1, s1, w886459, w105579 _ (G.w554305 (l.map Prod.snd)) rfl, w105579 _ ((fun x => G.w076561 (ν x)) * G.w554305 (l.map Prod.snd)) rfl,
        ((w838305 c' (w942729 u'.1) _ w087246).1 _).2.2, ((w862646 c' u'.1 _ w087246).2.2.2.2.2.2.1 ν).1, (v575289.w342984 G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨w942729 u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.w199037 t = K.w076561 μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(w557745 c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', w886459, w407511, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← w624511, ← w066881 _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end w675311.w776185
