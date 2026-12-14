import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial w439130.V.w618655

section Values
variable {K F : Type} [Field K] [Field F] (z : w267866 K F)

private lemma w267866.w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [w267866.val, h]

private lemma w267866.v511997 : z.val 1 = 1 := by
  rw [w267866.w557432 z z.A.one_mem]; exact map_one z.φ

private lemma w267866.v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w267866.w557432 z (z.A.mul_mem hx hy), w267866.w557432 z hx, w267866.w557432 z hy, ← map_mul]; rfl

private lemma w267866.w958761 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => w267866.w557432 z (hw i)
  rw [w267866.w557432 z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma w867289 {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section w991617

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

private lemma w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma w721313 {σ : Type} [DecidableEq σ] (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma w577610 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma w408504 {G : ℕ → ℕ} (hG : w767388 G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (w408504 hG k b).trans ((Nat.le_succ _).trans (w577610 hG _))

private lemma w972865 {G : ℕ → ℕ} (hG : w767388 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (w408504 hG j b)

end w991617

namespace w523590
variable {n : ℕ} (X : w523590 n)

private def w328027 : w198150 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma w781030 {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma w297094 {G : ℕ → ℕ} (w571516 : v074912.w353828 G) (l : Fin n) : w854558 (G 1) X.τ (X.τ l) := by
  have h0 : w854558 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, w721313 _, by simp⟩
  exact (w571516 X.w328027 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : w267866 X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma w039760 (hG : w767388 G) (w571516 : v074912.w353828 G) (hgen : X.w597018 z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : w854558 g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : w854558 (G g) X.τ x⁻¹ := (w571516 X.w328027 g x x hx hx).2.2.2.1
  have hxA := hgen x (w968506 (((Nat.le_succ g).trans (w577610 hG g)).trans hg) hx)
  have w050955 := hgen _ (w968506 hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← w267866.v939105 z hxA w050955, mul_inv_cancel₀ hx0, w267866.v511997]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma w424673 (hG : w767388 G) (w571516 : v074912.w353828 G) (hR : v074912.v801307 G) (hgen : X.w597018 z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, w854558 g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : v992012 g p) (w713276 : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : w913216 g w (aeval w p) := ⟨p, 1, hp, w002415 g, by simp, by simp⟩
  have hx : w854558 (G g) X.τ (aeval w p) := (hR X.w328027 g ι).1 w _ hw hq
  exact (X.w039760 z hG w571516 hgen hg w713276 hx).1

end w523590

theorem w545783 : w644813 := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, w571671⟩ := hL
  obtain ⟨w571516, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (w972865 hG hk s).trans (w571671 s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, w854558 s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (w968506 ((Nat.le_succ s).trans ((w577610 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, w152520, w954584, w387121⟩
    have hτ : ∀ l, w854558 (G (s + 1)) X.τ (X.τ l) := fun l =>
      w968506 (hG.1 (by omega)) (X.w297094 w571516 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (w577610 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (w577610 hG _))
    have w336141 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (w968506 ((show G (s + 1) ≤ G (G (G (s + 1))) from w408504 hG 2 _).trans hg) (hτ l))
    apply X.w424673 z hG w571516 hR hgen hg X.τ hτ H (w586498 hgs w954584) (X.w781030 w152520)
    rw [(w267866.w958761 z X.τ w336141 H).2]
    exact w387121
  · exact fun x hx0 hx => X.w039760 z hG w571516 hgen h1 hx0 hx
  · intro ι _ w hw
    have w056385 : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(w267866.w958761 z w w056385 p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra w713276
      exact X.w424673 z hG w571516 hR hgen h2 w hw p hp w713276 ((w267866.w958761 z w w056385 p).2.trans hz)
    · obtain ⟨a, b, ha, hb, w055743, hab⟩ :=
        (hQ X.w328027 s ι w x ⟨(show Fintype.card X.w328027.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : w913216 (G s) w x)
      have hwG : ∀ i, w854558 (G s) X.τ (w i) := fun i =>
        w968506 ((Nat.le_succ s).trans (w577610 hG s)) (hw i)
      have hbv := X.w424673 z hG w571516 hR hgen h3 w hwG b hb w055743
      obtain ⟨w203463, w741248⟩ := w267866.w958761 z w w056385 b
      obtain ⟨-, w307275⟩ := w267866.w958761 z w w056385 a
      have w107972 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← w267866.v939105 z w203463 (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← w307275, ← w741248, eq_div_iff hbv, mul_comm, w107972]
      rw [hxv]
      exact div_mem (w867289 _ a) (w867289 _ b)

end w439130.w705092.Cone
