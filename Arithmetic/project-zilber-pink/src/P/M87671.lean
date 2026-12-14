import P.M23661
import P.M81257
import P.M27290
import P.M07487

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w523430
open Matrix w581521 w174642.B w174642.w370419 B.w625294 MvPolynomial
open w581521.v568754 (v905798 w893910 w963817 w303234)
variable {D : w063846} {Γ N : Subgroup (w473129 D.n)} {M R k w r r' : ℕ} {θ : Fin r → w196953 D.L D.y₀ → ℂ} {Θ : Fin r' → w196953 D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.w249175) (fr : v568754.w640954) (w357546 : v568754.w846000) (w131407 : B.w645653) {Q : Type} [Fintype Q] {o : Q → w473129 D.n} (w802905 : ∀ q, o q ∈ D.w499190 M)
  (w538570 : ∀ μ ∈ D.w499190 M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr w357546 w131407 w802905 w538570 in
theorem v343061 (m : v827334 D.L D.y₀ θ M R ζ) (a : v724242 D.L D.y₀ (D.w499190 M)) (h : ∀ i, w232148 D.L D.y₀ (D.w499190 M) k (θ i))
    (ch : ∀ j f, w232148 D.L D.y₀ (D.w499190 M) (k * j) f → ∀ x ∈ v439092 D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, w012146 D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, w232148 D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, w012146 D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' v439092 D.L D.y₀ θ {J} = v439092 D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' v439092 D.L D.y₀ Θ {J} = v439092 D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → w196953 D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (v481252 (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, w232148 D.L D.y₀ (D.w499190 M) (k * j) (g x) := fun x => by
    have := w426605 (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ v481252 (o q))) fun q =>
      (v141761 ⊥ (k * w)).sum_mem fun i _ => (v141761 ⊥ _).smul_mem _ (w828577 (v905798 lv (w802905 q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ v481252 (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (w538570 μ u).2
    show g x (v481252 μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (w677642 (v905798 lv (w802905 q)) v)))
    show v481252 _ (v481252 μ B) = v481252 _ (v481252 (o q) B)
    rw [← w873907, ← w873907, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv w357546 w131407 a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, w012146 D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, w211252 h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have w747348 : (θ · B) ∈ v439092 D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := w574054 σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ v439092 D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le w747348).1 P p)).trans (map_zero σ)), (e.le w747348).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (w538570 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := v236714 (u := fun q i => σ (Θ i (v481252 (o q) B))) (v := fun q i => Θ i (v481252 (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (w677642 (v905798 lv (w802905 q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, w042049, w182631⟩ := ch j _ (fg x) _ w747348
        w042049 (s2 x J u (fun d y => b' _ _ _ (w211252 h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, w182631⟩ B b)
      have w456038 := w701572 σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have w475049 := w701572 σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at w456038
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [w456038, w475049]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := w677642 (v905798 lv (w802905 q)) b₁
  exact ⟨_, b₂.1, w063828 fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (w802905 q) _ _ b₁).symm),
    w063828 fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv w357546 w131407 w802905 in
theorem w359083 (a : v724242 D.L D.y₀ Γ) (a' : v724242 D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.w499190 M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (w196953 D.L D.y₀ → ℂ) // w232148 D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, w012146 D.L D.y₀ J B →
      p.1.2 (v481252 (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, v089970 (o q) J = v089970 γ J := by
  choose s s1 s2 using fun q => fin lv w357546 w131407 a' (fun p : {p : ℕ × (w196953 D.L D.y₀ → ℂ) // w232148 D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ v481252 (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (v141761 N _).sub_mem (w468676 (w828577 (v905798 lv (w802905 q)) p.2 (n _ (w802905 q))) _)
      (w468676 (w079639 l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((w131407 D Γ a).2.1 J u).1
  refine e.ge ⟨w893910 lv (w802905 q) u, fun f v => (w498117 lv (v568754.w648609 lv (v905798 lv (w802905 q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (v481252 (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (v568754.v834731 J).symm⟩).2 f v B b] using this
include lv fr w357546 w131407
theorem w903260 (w899098 : v568754.w950072) (M0 : 0 < M) (m : v827334 D.L D.y₀ θ M R ζ) (a : v724242 D.L D.y₀ Γ) {V} (cl : v556251 D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → w196953 D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      v715206 d K ∧ ζ ∈ K ∧ v748001 D.L D.y₀ θ (Γ ⊓ D.w499190 M) Θ K s ∧ w651722 D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (w899098 D).2 Γ a
  have f2 := (w899098 D).1 M M0
  have w207706 : ((Λ ⊓ D.w499190 M).subgroupOf (D.w499190 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.w499190 1) ⊓ (D.w499190 M).subgroupOf (D.w499190 1)).FiniteIndex
  have w702372 := inf_le_inf_right (D.w499190 M) le
  have a0 := v754230 lv w702372 (inf_le_right.trans f2.1) w207706
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, w802905, w538570⟩ := v302180 (Λ := D.w499190 M) (T := t1.toFinset) fun γ u => (t2 γ (v905798 lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, w450000, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w450000.ne'
  replace h : ∀ i, w232148 D.L D.y₀ (D.w499190 M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := w359083 (k := k) lv w357546 w131407 w802905 a0 (v754230 lv le_rfl (inf_le_right.trans f2.1) w207706) w702372 fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.w499190 M).mul_mem ((D.w499190 M).mul_mem u v.2) ((D.w499190 M).inv_mem u)⟩
  obtain ⟨S', w624511, w886459⟩ := fin lv w357546 w131407 a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := w624511.fintype
  obtain ⟨φ, c, p0, p1, p2, w042049⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → w196953 D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, w232148 D.L D.y₀ (Γ ⊓ D.w499190 M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (w232148 _ _ _ · (θ i)) (one_mul _)).mpr (w079639 inf_le_right (h i)), w468676 p.1.2 _, w468676 (w079639 inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', w087246⟩ : ∃ Θ : Fin _ → w196953 D.L D.y₀ → ℂ, (∀ i, w232148 D.L D.y₀ (Γ ⊓ D.w499190 M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := w186820 (p0 (e.symm i).1) (w468676 (w079639 inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, w012146 D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, w617143, w020316, w209388⟩ := v343061 lv fr w357546 w131407 w802905 w538570 m (v754230 lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((w087246 (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, w456038, w475049⟩ := w909238.w494846.w116106 w617143.toFinset
  refine ⟨_, _, Θ, 1, d, K, w456038, w475049 ζ (w617143.mem_toFinset.2 w020316), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    w209388 σ fun z y => x z (w475049 z (w617143.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => w886459 J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', w012146 D.L D.y₀ J B → w012146 D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((w956462 fr h' b).1 (v.ge ((w956462 fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [w087246, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((w063828 fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.w499190 M := g
    obtain ⟨q, i⟩ := (w538570 _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := w677642 (v905798 lv g) b
      obtain ⟨s, -, x⟩ := pa B (v481252 γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have w136914 : θ j (v481252 γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have w838305 := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, w136914, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, w136914, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at w838305
      refine Eq.trans ?_ w838305
      rw [← inv_mul_cancel_right (o q) γ, w873907]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [w963817, ← z, ← w963817, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, w087246, w042049, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [w087246, w042049, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem v723051 (w899098 : v568754.w950072) : v665085 := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  w903260 (D := ⟨n, L, J₀, h₀⟩) lv fr w357546 w131407 w899098 M0 m a cl
end w399838.w881619.w523430
