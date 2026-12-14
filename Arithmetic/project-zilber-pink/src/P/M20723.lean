import P.M46520
import P.M26734
import P.M72525

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p m N : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : w151962 n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : w427199 n A}

abbrev w459411 := ∀ {p : ℕ}, Loc p → Prop
theorem w912576 {P Q : w459411} (a : w225957 fun e _ => P e) (b : w225957 fun e _ => P e → Q e) : w225957 fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem w066048 {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → Prop} (h : w280016 fun p _ _ H μ Λ _ => Q p H μ Λ) {P : w459411}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : w225957 fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem v236714 (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem w956932 [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => w581521.w568236.w809764 (I := I) fun k => by
    obtain ⟨w, e⟩ := (w678882.w057660 k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (w678882.w057660 k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := v062926 I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (w678882.w057660 k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem w161820.w274352 (E : w161820 H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : w231902 H Λ (g.map τ)) : w231902 H Λ g := by
  have k : gᵀ * w825663 H.L A * g = w825663 H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, w367697]; exact L.w954675.w825663 h.1.2 (mul_nonsing_inv _ (w433939 h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← w600122, ← w045393]
  exact h.1.2 _
namespace w403676
variable (W : w403676 p H μ Λ) (o : a.v364617 p H μ Λ) (d : w544874 p I π) (u : IsRegular Γ.det)
include W o d u
theorem w171833 (m₁ : v974137 (Ideal.span {π}) x x₁) (t₁ : w568236 H a I x x₁ Y₁) (f₁ : w925180 H μ (Y₁ * Γ)) (m₂ : v974137 (Ideal.span {π}) x x₂)
    (t₂ : w568236 H a I x x₂ Y₂) (f₂ : w925180 H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := w433939 (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.w305471 o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (w433939 a₁)).symm ▸ w801746.2 (w752984 (v585129 μ).zero_mem _)⟩ ⟨m₂, t₂,
        w304167 f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem w924709 (x : R →+* A) {Z : w295602 n A} (z : w135607 H μ Λ Z) (f : w925180 H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, v974137 (Ideal.span {π}) x x' ∧ w568236 H a I x x' Y ∧ w925180 H μ (Y * Γ) := by
  have E := W.w113447 A I d.2.2.1 d.2.2.2.1
  have z' := w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (w734571.v480196 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := w318516 y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.w881410 z', one_mul] at this
end w403676

theorem w109001 (ty : w090124) (fb : w920562) (w656176 : w366161) (w603763 : w300258) (w520074 : w834877) (w952944 : w271132) (ext : w745613) : w584579 :=
  w912576 w520074 (w912576 w952944 (w912576 ext (w066048 (v008408 ty fb w656176) fun p e W ext w952944 w520074 r m R _ a x G₂ G g o w942729 w530770 al w741901 w109143 wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := w603763 p 1 _ _ W.hp.1 r.w857491.1.1 r.w857491.1.2.1
  replace l' := l' _ r.w857491.1
  obtain ⟨w382319, w174256, w382937, st⟩ := r.w318654
  have := w678882.v202846 r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => w678882.w598952 P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', w382319.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := v236714 (Ideal.quotientMap _ r.ι (w487574 (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (w530770 f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := w942729 _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : v974137 (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J w513829 using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (w952944 r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => w382319.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact w741901 _ _)
  obtain ⟨w097175, iA, -, ad⟩ := w520074 r
  obtain ⟨j, d, w083718, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact w097175 (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (w678882.w546603 r _ _) (w513829 i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j w083718
  have := pd'.2.2.1
  have w350519 : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨w066881, t2⟩, -⟩ := o.w368920 _ _ (w956932 pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, w678882.w546603 r d j⟩, Subtype.ext
    (by simpa using (w350519 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.w368920 _ _ w382319.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (w066881 f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((w350519 _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' w066881
  have w959806 := (ty2 Y t).1
  have w269608 : w568236 e.H a _ (r.ι.comp x₁) _ _ := w378780 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, w747348, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have w654381 := w179757 w959806 (r.A d).subtype
  have c1 := w040872 c (w665366 (((fb _ _ _ w382319 w174256).2 _ (w529939 w747348 r.ι r.w857491.2.1)).2.2 _ _ _ b w269608) (w433939 w654381))
  obtain ⟨G', hG'⟩ := ((W.v424036 P).w549671 wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← w769529 (w433939 w959806), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : w231902 e.H ⊤ c₀ := (W.v424036 P).w274352 r.ι inj (hc ▸ w939312 (w860305 w654381) ⟨w109143, fun _ _ _ => trivial⟩)
  have c0 : w697109 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.w857491.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (w382937.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) w747348 wn (w860305 a0) (w665366 c0 (w433939 a0))
  have w741447 := v592540 W.hp.1 W.hp.2 w382319
  have t1 := w378780 t1 r.ι (w487574 _)
  have w894543 : v974137 (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ w741447 w894543).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ w741447 t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ w741447 m1).1.unique (co _ _ w894543 t') w269608, mul_assoc, ← Matrix.map_mul, e1, w769529 (w433939 a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 w109143.1), nonsing_inv_nonsing_inv _ (w433939 w654381)])))

end w581521.w380013.w559729
