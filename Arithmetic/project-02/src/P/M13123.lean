import P.M96740

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w823593
open w439130.w705092.Order v256363

private lemma w143078 {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun w336925 => hx (hy.1 w336925)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section w891620

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma w192876 (hC : w108579) (ε : Fin (d + 2) → Sym2 V) : w891620 1 ε ε :=
  (hC _ _ ε).1

private lemma w891620.inv' (hC : w108579) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.v895175 (d + 2))}
    (h : w891620 φ ε ε') : w891620 φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma w891620.trans' (hC : w108579) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.v895175 (d + 2))} (h : w891620 φ ε ε') (h' : w891620 ψ ε' ε'') :
    w891620 (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end w891620

variable {k d : ℕ}

private lemma w570904 : Continuous (w767388.v717013 : w767388 k d → v114827 d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def w844061 (Q : w032377 k d) (u : w767388 k d) : Set (w767388 k d) := {x | ∃ β, w891620 β (Q.ε x) (Q.ε u)}

private lemma w574539 (hE : w080205) (Q : w032377 k (d + 2)) (x : w767388 k (d + 2)) :
    ∀ᶠ y in 𝓝 x, w891620 (Q.R.K x.v717013 y.v717013) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma w088933 (hC : w108579) (hE : w080205) (Q : w032377 k (d + 2)) (u : w767388 k (d + 2)) :
    IsClopen (w844061 Q u) := by
  refine w143078 fun x => ?_
  filter_upwards [w574539 hE Q x] with y hy
  simp only [w844061, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.v717013 y.v717013, w891620.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.v717013 y.v717013)⁻¹, w891620.trans' hC (w891620.inv' hC hy) hβ⟩

private lemma w794508 (hW : w014962) (hF : w031371) (Q : w032377 k (d + 2)) (u : w767388 k (d + 2)) (v : Fin k) :
    ¬v556251 (Q.ε u) .univ v := by
  intro w573381
  have w161146 : w141930 (Q.ε u) := (Q.edges u).1
  have w264725 : ∀ w, v556251 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := w161146.2 v w
    obtain ⟨n, hn, hn1⟩ := w573381
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have w519863 : v380217 (Q.ε u) v (v394181 .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (v394181 .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (v394181 .univ ^ n)).1 (v394181 .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (v394181 .univ ^ m)).1 (v394181 .univ ^ n)).2
    rw [w519863, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ w161146.1).2 w264725
  have hc : 0 < w639045 (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold w639045
    have : Nonempty (Quot fun v w => v380217 (Q.ε u) v (v394181 (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.w236986
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def w178190 (Q : w032377 k d) (u : w767388 k d) (v : Fin k) (P : w145324 (Q.ε u) v) (x y : w767388 k d) : P.G :=
  open Classical in
  if x ∈ w844061 Q u ∧ y ∈ w844061 Q u then P.κ (Q.ε x) (Q.R.K x.v717013 y.v717013) (Q.ε y) else 1

private lemma w211409 (hC : w108579) (hE : w080205) (Q : w032377 k (d + 2)) (u : w767388 k (d + 2))
    (v : Fin k) (P : w145324 (Q.ε u) v) : w538774 (w178190 Q u v P) := by
  have w976298 := w088933 hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold w178190
    split_ifs with h
    · rw [hK.1 x.v717013]
      exact ((P.w727006 (Q.ε x) h.1).2.1 1 (w192876 hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ w844061 Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.v717013 x''.v717013 = Q.R.K x'.v717013 x''.v717013 * Q.R.K x.v717013 x'.v717013 := by
        filter_upwards [(w570904.tendsto x).eventually (hK.2 x.v717013)] with x' h'
        exact (w570904.tendsto x').eventually h'
      filter_upwards [w976298.isOpen.mem_nhds hx, w574539 hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [w976298.isOpen.mem_nhds hx', w574539 hE Q x', hk] with x'' hx'' w009678 w053627
      simp only [w178190, hx, hx', hx'', and_self, ite_true]
      rw [w053627]
      exact ((P.w727006 (Q.ε x) hx).1 _ _ hc1).1 _ _ w009678
    · have hO := w976298.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [w178190, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def w804337 (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma w920989 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := w804337 B G; v431334 G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := w804337 B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma w269727 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' w425588
  obtain ⟨x', hx'⟩ := w425588
  rw [← hx']
  simp [smul_eq_mul]

private lemma w759352 {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := w143078 fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma w711146 (hC : w108579) (hE : w080205) (Q : w032377 k (d + 2)) (x : ℝ → w767388 k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.v895175 (d + 2))) (hf : v339536 Q.R.K (fun θ => (x θ).v717013) f)
    (w029106 : f 0 = 1) (θ : ℝ) : w891620 (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | w891620 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := w143078 fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (w574539 hE Q (x θ))] with θ' h1 h2
    show w891620 (f θ') _ _ ↔ w891620 (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := w891620.trans' hC h (w891620.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact w891620.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | w891620 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show w891620 (f 0) _ _
    rw [w029106]
    exact w192876 hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | w891620 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem w498196 : w172565 := by
  intro hP w491196 hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (w794508 hP.w649264 hP.w560707 Q u v)
  have w214777 : IsClopen (w844061 Q u) := w088933 hC hE Q u
  obtain ⟨t, hcov, hn⟩ := w491196 (w767388 k (d + 2)) P.G P.G (w178190 Q u v P)
    (w211409 hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := w767388 k (d + 2) × P.G
      top := t
      act := w804337 _ _
      π := Prod.fst
      principal := w920989 _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      w167406 := P.act
      t₀ := P.pt (Q.ε u) 1
      c := P.c
      w292255 := P.w292255
      w475532 := P.w475532 }, w844061 Q u, ⟨1, w192876 hC _⟩, w214777, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, w029106, hf2⟩ := hφ
  obtain ⟨γ, w056674, w006247, w884442⟩ := hg
  have w535796 : ∀ θ, x θ ∈ w844061 Q u := by
    have h := (w214777.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' w844061 Q u := h ▸ mem_univ θ
    exact this
  have w120650 := w711146 hC hE Q x hx f hf w029106
  have w451795 := P.w727006 (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with w903910
  have w784203 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = w178190 Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (w574539 hE Q (x θ))] with θ' h1 h2
    simp only [E, w178190, w535796 θ, w535796 θ', and_self, ite_true]
    rw [h1]
    exact (w451795.1 (f θ) (Q.ε (x θ)) (w120650 θ)).1 _ _ h2
  have w185360 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = w178190 Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [w269727 _ t hn γ w056674 θ] with θ' h
    have e1 : (γ θ).1 = x θ := w006247 θ
    have e2 : (γ θ').1 = x θ' := w006247 θ'
    rwa [e1, e2] at h
  have w076856 : E 0 = 1 := by
    simp only [E, w029106]
    exact (w451795.2.1 1 (w192876 hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    w759352 (fun a b => w178190 Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) w185360
      (fun θ => (w784203 θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [w076856]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := w884442
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← w006247 (2 * Real.pi), ← w006247 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : w891620 φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := w120650 (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (w451795.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (w451795.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := w451795.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.w475532 (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end w439130.w705092.w823593
