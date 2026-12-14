import P.M21129
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology w341306
namespace w675311.w776185.w740907
variable {n N k : ℕ} {J : Type}

theorem v532100 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (t v : F) : HasDerivAt (fun s : ℂ => t + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t

theorem w482450 {G : E k → J → w704041 N} {Ω D O l L} {P : E n × E k → E N} (g : w127666 G Ω D O l L P) {z : E n} {y : E k}
    (hz : z ∈ D) (hy : y ∈ O) (u : E n) (v : E k) :
    HasDerivAt (fun s : ℂ => P (z + s • u, y + s • v)) (fderiv ℂ P (z, y) (u, v)) 0 ∧
      ∀ᶠ s : ℂ in 𝓝 0, y + s • v ∈ O ∧ P (z + s • u, y + s • v) ∈ v439092 (G (y + s • v)) := by
  refine ⟨(g.w464246 (z, y) ⟨hz, hy⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((v532100 z u).prodMk (v532100 y v))
    (by simp), ?_⟩
  filter_upwards [(v532100 z u).continuousAt.eventually_mem (g.w187987.2.1.mem_nhds (by simpa using hz)),
    (v532100 y v).continuousAt.eventually_mem (g.w187987.2.2.mem_nhds (by simpa using hy))] with s a b
  exact ⟨b, (g.mem _ a _ b).1.1⟩

theorem left {P : E n × E k → E N} {z : E n} {y : E k} (h : DifferentiableAt ℂ P (z, y)) (u : E n) :
    fderiv ℂ (fun z' => P (z', y)) z u = fderiv ℂ P (z, y) (u, 0) :=
  DFunLike.congr_fun (HasFDerivAt.comp (g := P) (f := fun z' => (z', y)) z h.hasFDerivAt (hasFDerivAt_prodMk_left z y)).fderiv u

theorem v776099 {G : E k → J → w704041 N} {Ω D O l L} {P : E n × E k → E N} (g : w127666 G Ω D O l L P) {x : E N} {y : E k}
    (hx : x ∈ v439092 (G y)) (w976298 : x ∈ Ω) (hl : w530770 l x = 1) (hy : y ∈ O) {v : E k} {c : J → ℂ}
    (sc : ∀ t ∈ O, ∀ z ∈ v439092 (G t), ∀ a : ℂ, a ≠ 0 → a • z ∈ v439092 (G t))
    (w601501 : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ v439092 (G (y + t • v))) →
      ∀ j, w327731 (G y) x ν j + c j = 0) {ν : E N} (h : ∀ j, w327731 (G y) x ν j + c j = 0) :
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ v439092 (G (y + t • v)) := by
  obtain ⟨hz, e⟩ := g.w069986 y hy x ⟨hx, w976298⟩ hl
  obtain ⟨d0, c0⟩ := w482450 g hz hy 0 v
  have h0 := w601501 _ _ d0 (by simpa using e) (c0.mono fun _ a => a.2)
  have h1 : w327731 (G y) (P (L x, y)) (ν - fderiv ℂ P (L x, y) (0, v)) = 0 := by
    rw [e]
    funext j
    have a := h j
    have b := h0 j
    simp only [w327731, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply] at a b ⊢
    linear_combination a - b
  obtain ⟨a, u, e1⟩ := ((g.mem _ hz _ hy).2.2.2 _).1 h1
  rw [left (g.w464246 _ ⟨hz, hy⟩).differentiableAt] at e1
  obtain ⟨d1, c1⟩ := w482450 g hz hy u v
  have d2 := v532100 (1 : ℂ) a
  refine ⟨fun s => (1 + s • a) • P (L x + s • u, y + s • v), ?_, by simpa using e, ?_⟩
  · convert d2.fun_smul d1 using 1
    have e2 : ((u, v) : E n × E k) = (u, 0) + (0, v) := by simp
    rw [e2, map_add, eq_add_of_sub_eq e1]
    simp only [zero_smul, add_zero, one_smul]
    abel
  · filter_upwards [c1, d2.continuousAt.eventually_ne (y := 0) (by simp)] with s p q
    exact sc _ p.1 _ p.2 _ q

end w675311.w776185.w740907
