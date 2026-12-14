import P.M40825
import P.M09255
set_option autoImplicit false

open w242173.K w595962 w595962.v274497 in
theorem w249175.P.w297448 (w661475 : w249175.w573538) (tr : w595962.w028547) (add : w595962.v274497.v105724) (clear : w595962.v274497.v462320)
    (least : w595962.v274497.w920012) (monic : w595962.v274497.w866591) : w249175.w364420 := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, w949345, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : v422919 M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold v422919
    rw [show w502884 (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at w949345
  obtain ⟨d, d0, hd⟩ := w249175.P.w929217.w029846 x hx (clear L _ x).1
  obtain ⟨m, m0, hm, w293545⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, w609057, w769206, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : w249175.Q)) m z.w499241 (w249175.P.w929217.rep _ d0 w949345)
    fun b => ⟨(hd b).1.map (algebraMap L w249175.Q).toIntAlgHom, fun e => w293545 b fun e' => e (congrArg Subtype.val e')⟩
  choose v w743629 w573381 ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => w249175.P.w929217.w029846 (v i) (w573381 i) (clear L _ (v i)).1
  have e : ∀ i, v748800 (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : w249175.Q)) * v748800 (v i) := fun i =>
    w249175.P.w929217.rel (algebraMap L w249175.Q) (c i) (v i) _
  have s := fun i => w249175.P.w929217.v709014 (d := MvPolynomial.C (c i : w249175.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (w743629 i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (w529675 (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (w249175.P.w929217.v284890 (G := G) le_rfl).trans (w661475.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (w661475.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize w249175.w731930 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, w249175.P.w929217.v029958 Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, w609057, fun t a => (isIntegral_natCast n).mul (w769206 t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => w249175.P.w929217.v008408 n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).w012600, w249175.P.w929217.w269440 _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, w249175.P.w929217.w269440 _ h3⟩
  · have := w249175.P.w929217.v485831 (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
