import P.M20449
import P.M23546

noncomputable section

open Filter Topology

namespace w675311.w776185

theorem w412483 : v285448 → w871099 := by
  intro C n a Z
  obtain ⟨d1, -, d3, w485701, -⟩ := C.D1 n Z
  have w586492 := (C.w400965 n).1
  have ne : ∀ c : w289150 n Z.M, w660551 c → ∀ y ∈ c.target, (v511422 (toP c y)).det ≠ 0 := fun c h y m z => by
    have := (d3 c (d1 c h).1 y m).2.2
    rw [(w586492 _ ((d1 c h).2 y m).1).1, z] at this
    simp at this
  have w683317 : ∀ c c' : w289150 n Z.M, w660551 c → w660551 c' → ∀ x ∈ c.source, x ∈ c'.source →
      (v511422 (toP c (c x))).det = (v511422 (toP c' (c' x))).det * (v511422 (v159054 c c' (c x))).det := fun c c' h h' x m m' => by
    rw [(w485701 c c' (d1 c h).1 (d1 c' h').1 x ⟨m, m'⟩).2.2.1, (w586492 _ ((d1 c' h').2 _ (c'.map_source m')).1).2.2.1, Matrix.det_mul]
  have op : ∀ c c' : w289150 n Z.M, IsOpen (c.target ∩ c.symm ⁻¹' c'.source) := fun c c' => c.isOpen_inter_preimage_symm c'.open_source
  have nb : ∀ c c' : w289150 n Z.M, ∀ x ∈ c.source, x ∈ c'.source → c.target ∩ c.symm ⁻¹' c'.source ∈ 𝓝 (c x) := fun c c' x m m' =>
    (op c c').mem_nhds ⟨c.map_source m, by rw [Set.mem_preimage, c.left_inv m]; exact m'⟩
  have w499379 : ∀ c c' : w289150 n Z.M, w660551 c → w660551 c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source, DifferentiableAt ℂ (c' ∘ c.symm) y :=
    fun c c' h h' y m => by
      have := ((w485701 c c' (d1 c h).1 (d1 c' h').1 (c.symm y) ⟨c.map_target m.1, m.2⟩).2.2.2.2.2 h h').1
      rwa [c.right_inv m.1] at this
  have hd : ∀ c c' : w289150 n Z.M, w660551 c → w660551 c' → ∀ y ∈ c.target ∩ c.symm ⁻¹' c'.source,
      DifferentiableAt ℂ (fun y => (v511422 (v159054 c c' y)).det) y := fun c c' h h' y m =>
    w492572.w557112 fun i j => differentiableAt_pi.1 (w492572.w197245 ((C.w160042 _ _ _ _ (op c c') fun z q =>
      (w499379 c c' h h' z q).differentiableWithinAt).contDiffAt ((op c c').mem_nhds m)) (Pi.single j 1)) i
  have hp : ∀ Γ, w145366 a Z Γ → ∀ (c : w289150 n Z.M) x, w660551 c → x ∈ c.source →
      ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (w377796 a Γ c) y := fun Γ p c x h m => by
    obtain ⟨-, c', h', m', q⟩ := p.2 x
    have q' : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℂ (w377796 a Γ c') ((c' ∘ c.symm) y) :=
      (w499379 c c' h h' _ (mem_of_mem_nhds (nb c c' x m m'))).continuousAt.eventually (by rw [Function.comp_apply, c.left_inv m]; exact q)
    filter_upwards [nb c c' x m m', q'] with y u v
    refine (((hd c c' h h' y u).pow a).mul (v.comp y (w499379 c c' h h' y u))).congr_of_eventuallyEq ?_
    filter_upwards [(op c c').mem_nhds u] with z w
    have := w683317 c c' h h' _ (c.map_target w.1) w.2
    rw [c.right_inv w.1] at this
    change w377796 a Γ c z = (v511422 (v159054 c c' z)).det ^ a * w377796 a Γ c' (c' (c.symm z))
    simp only [w377796]
    rw [this, c'.left_inv w.2]
    ring
  intro Γ p
  have nz : ∀ c : w289150 n Z.M, w660551 c → ∀ y ∈ c.target, w377796 a Γ c y ≠ 0 := fun c h y m =>
    mul_ne_zero (pow_ne_zero a (ne c h y m)) (p.2 _).1
  refine ⟨fun c x h m => ⟨hp Γ p c x h m, nz c h _ (c.map_source m), fun c' h' m' => ⟨w683317 c c' h h' x m m',
    eventually_of_mem (nb c c' x m m') (hd c c' h h')⟩, fun ζ e => w492572.v485831 (hp Γ p c x h m) (nz c h _ (c.map_source m)) p.1 e⟩,
    fun Γ' p' => w492572.w708435 (E := E n) fun x => ?_⟩
  have m := mem_chart_source (E n) x
  have h := Z.w499379 x
  generalize chartAt (E n) x = c at m h
  filter_upwards [hp Γ' p' c x h m, hp Γ p c x h m, c.open_target.mem_nhds (c.map_source m)] with y u v w
  refine (u.mul (v.inv (nz c h y w))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds w] with z k
  exact (mul_div_mul_left _ _ (pow_ne_zero a (ne c h z k))).symm.trans (div_eq_mul_inv _ _)

end w675311.w776185
