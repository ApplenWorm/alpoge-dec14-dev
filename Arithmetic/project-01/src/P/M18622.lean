import P.M72585
import P.M49662

set_option autoImplicit false

noncomputable section
namespace w810138.w527224.w497977
open w810138.w250134 MvPolynomial Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 w468274 w177209)

theorem w963817 (hL : v972529) {g : ℕ} (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : v886128 (γ * δ).1 = v886128 γ.1 * v886128 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem w601351 {g N : ℕ} {γ δ : w467740 g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : w217070 N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem w409273 {n : ℕ} {w w579066 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball w579066 r) :
    w364621 w ∈ ball (w364621 w579066) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem w527488 (w183395 : w666576) (hP1 : F.w047994) (w513829 : w468798.w710860) (hA : w193751) (w428395 : w550012) (hL : v972529) : w296086 := by
  intro g M m n w980278 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU w511153 hl ok w217862 s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := w980278; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × v574918 g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : v996760 (g + g) (Fin m) → Fin m ⊕ Bool × v574918 g → ℂ := fun q =>
    Sum.elim q.2 fun k => v482476 l c₀ (sym (w701003 k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ w377109 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (w701003 b p.2.1) ∈ w499241 g ∧ w814753 M (sym (w701003 b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, w560602, -⟩ := (w511153.w715738 p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, w560602⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (w701003 b (w468274 γ.1 p.2).1) = v089970 (ρ b γ).1 (sym (w701003 b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(w511153.w163620 γ p hp).1, (w511153.w163620 γ p hp).2]
  let cls : Γ → Bool → v460876 g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have w394419 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (w468274 γ.1 p.2) = f (w468274 δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, w468274]
    · have hp' := hτ b _ (w511153.w511153.w050415 δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := w428395 g M w980278 c₀ (ρ b (γ * δ⁻¹)) (w511153.st b _).1 (w511153.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact w601351 (congrFun e b))
      have h3 : sym (w701003 b (w468274 γ.1 p.2).1) = v089970 (ρ b (γ * δ⁻¹)).1 (sym (w701003 b (w468274 δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← w963817 hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show v482476 l c₀ (sym (w701003 b (w468274 γ.1 p.2).1)) a = v482476 l c₀ (sym (w701003 b (w468274 δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have w000881 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (w965520 (v132272 J))) =
      eval (w364621 w) (w965520 (v132272 J)) := fun w => eval_rename _ _ _
  have w351557 : ∀ w : Option (Fin n) → ℂ, w364621 (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (w744098.2 fun _ => rfl).symm
  let φ' : w377109 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (w377109 T).subtype
  have w573381 : ∀ a ∈ w377109 T, val φ' a = G.j (s a) := fun a ha => w273828 φ' ha
  obtain ⟨q, hq, e⟩ := w872861 w183395 hP1 x hx G.j (rename (finSuccEquiv n).symm (w965520 (v132272 J)))
    {a | ∃ q, (w364621 a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := w511153.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [w351557], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [w000881]; exact (w511153.w511153.mem _ hq).1)
    (fun w579066 h0 => by
      rw [w000881] at h0
      obtain ⟨r, hr, 𝓑, w277002, w747348, w583709⟩ := w511153.w511153.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (w468274 (Function.invFun cls c).1 (t (w364621 w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ w277002, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (w747348 t ht).2 (w364621 w) (w409273 hr hw)
        have hm' := fun w hw => w511153.w511153.w050415 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (w364621 (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (w364621 w)) w :=
          ((w747348 t ht).1 _ (w409273 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => w468274 (Function.invFun cls c).1 (t (w364621 w))) w :=
          (DifferentiableAt.comp (g := w177209 (Function.invFun cls c).1) (f := fun w => (t (w364621 w)).1) w
            (((w513829 _).2.2 _).1 _ (w511153.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : v996760 (g + g) (Fin m) => v482476 l c₀ (sym (w701003 b q.1)) a) w
            (w308537 hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := w583709 _ hq (w409273 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = w468274 γ (t (w364621 a.1)) from e']
        exact w394419 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (w364621 a.1, t (w364621 a.1)) ((w747348 t ht).2 _ (w409273 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, w780697, -, u4⟩, hφ⟩ := w217862 _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (w744098.1 (rfl : w364621 a.1 = w364621 a.1) i).trans (w744098.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [w780697 i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [w573381 b (w498144 hb), hs b hb])
    (by
      have e1 : (eval (w364621 fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (w059768 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w364621, w059768, w573381 _ (w113124 T i), w521144]
      rw [w000881]
      have w632629 : J ≠ 0 := fun w632629 => w511153.nd (by rw [w632629]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) w632629 ?_
      refine w297603 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact w896293 (by omega) k)
  refine ⟨_, hq, congrArg w364621 (funext fun i => w573381 _ (w113124 T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (w573381 _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (w573381 _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (w573381 _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end w810138.w527224.w497977
