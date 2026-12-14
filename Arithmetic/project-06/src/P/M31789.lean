import P.M89658
import P.M16899

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 w538742

section Pair
variable {A : v166225} {n : ℕ} {S : v501792 A n} {P : A.w682678} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.v129527} {E : w648824 A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem w561867.w134018 (w572015 : w561867 top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (w572015.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem w561867.w885630 (w572015 : w561867 top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (w572015.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem w561867.v934686 (w572015 : w561867 top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (w572015.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem w561867.w826575 (w572015 : w561867 top bot o) :
    Function.Involutive (w657009 top bot) :=
  w477929 w572015.w134018 w572015.w885630 w572015.v934686

omit [DecidableEq σ] in
private theorem w704423 (w572015 : w561867 top bot o) :
    ∑ α, min (o α) (o (w657009 top bot α)) + w684347 top o = ∑ α, o α := by
  classical
  have ht := w572015.w134018
  have key : ∀ α, min (o α) (o (w657009 top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [w030309 ht, w572015.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [w779972 w572015.w885630 w572015.v934686, w572015.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [w572015.v934686 β' β])]
      omega
    simp only [not_exists] at h h'
    rw [w899153 h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = w684347 top o := by
    rw [Finset.sum_comm, w684347, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem w739389 (w572015 : w561867 top bot o)
    (w378092 : ∀ α l, w499190 (fun j : Fin n => w308158 o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    w499190 (fun j : Fin n => w308158 o (bot β, j)) l ≤
      w499190 (fun j : Fin n => w308158 o (top β, j)) l := by
  rw [w378092, w378092, w572015.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem w682242 (S : v501792 A n) (f g h : σ × Fin n → ℝ) :
    w915440 S f (fun q => g q + h q) = w915440 S f g + w915440 S f h := by
  simp only [w915440, mul_add, Finset.sum_add_distrib]

private theorem w887442 (S : v501792 A n) (f g h : σ × Fin n → ℝ) :
    w915440 S (fun q => f q + g q) h = w915440 S f h + w915440 S g h := by
  simp only [w915440, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem w897899 (order : w566316) (S : v501792 A n) (ho : ∀ α, o α ≤ n) :
    w915440 S (fun q => (w308158 o q : ℝ)) (fun q => (w308158 o q : ℝ)) = w113447 S (w308158 o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem w667792 (order : w566316) (S : v501792 A n) (w572015 : w561867 top bot o)
    (ho : ∀ α, o α ≤ n) :
    w915440 S (fun q => (w308158 o q : ℝ)) (fun q => (w308158 (o ∘ w657009 top bot) q : ℝ)) =
      w113447 S (w308158 o) 0 ^ 2 - w684347 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ w657009 top bot) (fun α => ho _), (order S o ho).1,
    ← w704423 w572015]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem w858024 (order : w566316) (S : v501792 A n) (w572015 : w561867 top bot o)
    (ho : ∀ α, o α ≤ n) :
    w915440 S (fun q => (w308158 (o ∘ w657009 top bot) q : ℝ)) (fun q => (w308158 o q : ℝ)) =
      w113447 S (w308158 o) 0 ^ 2 - w684347 top o * S.κ := by
  rw [(order S (o ∘ w657009 top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← w704423 w572015]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem w168660 (order : w566316) (S : v501792 A n) (w572015 : w561867 top bot o)
    (ho : ∀ α, o α ≤ n) :
    w915440 S (fun q => (w308158 (o ∘ w657009 top bot) q : ℝ))
      (fun q => (w308158 (o ∘ w657009 top bot) q : ℝ)) = w113447 S (w308158 o) 0 ^ 2 := by
  rw [(order S (o ∘ w657009 top bot) (fun α => ho _)).2.2.2.1 (o ∘ w657009 top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (w572015.w826575.toPerm _) o

variable (point : w289083) (order : w566316) (hP : P ∈ S.W) (w405995 : w369767 fun ω α => E α ω)
  (w572015 : w561867 top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP w405995 w572015 in
private theorem w880839 [Finite σ] (frame : w999350 P w) (t : A.v129527) :
    w999350 P (w025540 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame w405995).w381272 top bot (fun _ => t)
    ⟨w572015.w134018, w572015.v934686⟩).1

include point order hP w405995 w572015 ho in
private theorem w854979 (frame : w999350 P w) (x y : A.v129527)
    (hd : IsUnit (P.2 (y - x))) :
    w999350 P (w446290 top bot x y w) ∧ S.v749107 (w025540 top bot (fun _ => x) w) (w308158 o) P E =
      S.v749107 (w446290 top bot x y w) (w308158 o) P E := by
  have f1 := w880839 point hP w405995 w572015 frame x
  have hu := w308403 P w572015.w885630 hd
  have f2 := w940776 P f1 hu
  obtain ⟨w207706, w694113⟩ := (point S P _ E hP f2 w405995).w381272 bot top (fun _ => 1)
    ⟨w572015.w885630, fun β β' e => w572015.v934686 β' β e.symm⟩
  refine ⟨w207706, ?_⟩
  rw [w446290, w694113 _ fun β => .inr (w739389 w572015 (order S o ho).2.2.1 β),
    w234895 S hP w405995 f1 hu]

include point hP w405995 w572015 in
private theorem w664304 (x y : A.v129527) (f : w999350 P (w446290 top bot x y w)) :
    S.v749107 (w446290 top bot y x w) (w308158 o) P E =
      S.v749107 (w446290 top bot x y w) (w308158 (o ∘ w657009 top bot)) P E := by
  have inv := w572015.w826575
  obtain ⟨-, e⟩ := (point S P _ E hP f w405995).sub (w657009 top bot)
    (w308158 (o ∘ w657009 top bot))
    (w308158 o) inv.injective (fun β j => by simp [w308158, inv β])
    (fun q hq => absurd ⟨w657009 top bot q.1, inv q.1⟩ hq)
  rw [e, w353994 w572015.w134018 w572015.w885630 w572015.v934686]

include point order hP w405995 w572015 ho in
private theorem w207084 (frame : w999350 P w) (x y : A.v129527) (hd : IsUnit (P.2 (y - x))) :
    w530770 (S.v749107 (w025540 top bot (fun _ => x) w) (w308158 o) P E)
      (S.v749107 (w025540 top bot (fun _ => y) w) (w308158 o) P E) =
      w113447 S (w308158 o) 0 ^ 2 - w684347 top o * S.κ := by
  obtain ⟨f, ex⟩ := w854979 point order hP w405995 w572015 ho frame x y hd
  obtain ⟨-, w445233⟩ := w854979 point order hP w405995 w572015 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, w445233, w664304 point hP w405995 w572015 x y f,
    ((point S P _ E hP f w405995).metric _ _).2.2.2, w667792 order S w572015 ho]

include point hP w405995 w572015 in
private theorem w605479 (x y s : A.v129527) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : w999350 P (w446290 top bot x y w)) (f' : w999350 P (w446290 top bot x s w)) :
    S.v749107 (w446290 top bot x y w) (w308158 o + w308158 (o ∘ w657009 top bot)) P E =
      S.v749107 (w446290 top bot x s w) (w308158 o + w308158 (o ∘ w657009 top bot)) P E := by
  have ht := w572015.w134018
  have hb := w572015.w885630
  have w821279 := w572015.v934686
  have hu := w308403 P hb he
  have f2 := w940776 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (w308158 o + w308158 (o ∘ w657009 top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (w308158 o + w308158 (o ∘ w657009 top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, w308158, Function.comp_apply, w030309 ht, w779972 hb w821279]
    exact add_comm _ _
  obtain ⟨-, w694113⟩ := (point S P _ E hP f2 w405995).w381272 bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => w821279 β' β e.symm⟩
  have key : w025540 bot top (fun _ => (y - x) - (s - x))
      (w155615 (w629338 bot (s - x)) (w446290 top bot x y w)) =
      w155615 (w629338 bot (y - x)) (w446290 top bot x s w) := by
    refine w665341 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [w116921 _ _ _ (fun β' => (w821279 β β').symm)]
      simp only [w155615, w222420 _ (fun β' => (w821279 β β').symm),
        w419543 ht w821279]
    · rw [w555371 hb]
      simp only [w155615, w101651 hb, w222420 _ (fun β' => (w821279 β β').symm),
        w419543 ht w821279, w515932 ht hb w821279]
      ring
    · rw [w116921 _ _ _ h']
      simp only [w155615, w222420 _ h', w108136 _ _ _ h h']
  rw [← w234895 S hP w405995 f hu, ← w694113 _ fun β => .inr fun l => (congrArg (w499190 · l) (sym β)).le,
    key, w234895 S hP w405995 f' (w308403 P hb hd)]

include point order hP w405995 w572015 ho in
private theorem w824393 (frame : w999350 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.v163401 P).M.F) (s : A.v129527) (t : v608917 P.1) (hQ : IsUnit (Q : v608917 P.1))
    (w082701 : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : v608917 P.1))) :
    ∑ v, w113447 S (w308158 o) 0 * (w113447 S (w308158 o) 0 -
        dist (u v) (S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E)) -
      w684347 top o * S.κ ≤
      w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t))
        (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.v129527)) := by rwa [map_natCast]
  have hq := w308403 P w572015.w885630 hQ'
  have w524152 := w940776 P frame hq
  have node : ∀ (c : A.v129527) (t' : v608917 P.1), P.2 (Q : A.v129527) * t' = P.2 c →
      S.ξ P.1 E (w771942 top bot t'
        (Matrix.of fun α l => P.2 (w155615 (w629338 bot (Q : A.v129527)) w α l)))
        (w308158 o) = S.v749107 (w025540 top bot (fun _ => c) w) (w308158 o) P E := fun c t' h => by
    rw [w875688 P w572015.w885630 w572015.v934686 w _ c t' h]
    exact w234895 S hP w405995 (w880839 point hP w405995 w572015 frame c) hq _
  have w925635 : ∀ v, S.ξ P.1 E (w771942 top bot (N v : v608917 P.1)
      (Matrix.of fun α l => P.2 (w155615 (w629338 bot (Q : A.v129527)) w α l))) (w308158 o) =
      S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact w082701)
  have h0 : w903466.w225675
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (w155615 (w629338 bot (Q : A.v129527)) w α l))
      (w308158 o)) = w113447 S (w308158 o) 0 := by
    rw [← ((point S P w E hP frame w405995).metric (w308158 o) (w308158 o)).2.1]
    exact congrArg w903466.w225675 (w234895 S hP w405995 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot w572015
  have law := (S.cont P hP).w482450 E _ (w308158 o) top bot k N u t w405995 w524152 w572015.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [w925635, h0] using law


include point order hP w405995 w572015 ho in
private theorem w112107 (frame : w999350 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.v129527) (t : v608917 P.1) (hQ : IsUnit (Q : v608917 P.1))
    (w082701 : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : v608917 P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (w972962 : ∀ v, c v ≤ 1) :
    dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1))
        (fun v => c v • S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E)
        (w356867 t))
      ((∑ v, c v) • S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) ≤
      √(2 * (w684347 top o * S.κ)) := by
  have hr : ∀ x : A.v129527, w903466.w225675 (S.v749107 (w025540 top bot (fun _ => x) w) (w308158 o) P E) =
      w113447 S (w308158 o) 0 := fun x =>
    ((point S P _ E hP (w880839 point hP w405995 w572015 frame x) w405995).metric (w308158 o)
      (w308158 o)).2.1
  have hc := w824393 point order hP w405995 w572015 ho frame (k + 2) Q N
    (fun v => c v • S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E) s t hQ w082701
    hN hu
  simp only [w457648 (w972962 _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have w591984 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have w459568 : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      w903466.w225675 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) ^ 2 -
      w684347 top o * S.κ ≤
      w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1))
        (fun v => c v • S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E)
        (w356867 t)) (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) := by
    have e : ∑ v, w113447 S (w308158 o) 0 * (w113447 S (w308158 o) 0 - (1 - (c v : ℝ)) * w113447 S (w308158 o) 0) =
        (∑ v, (c v : ℝ)) * w113447 S (w308158 o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, w591984] at hc
    rw [hr]
    exact hc
  have w713276 : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have w428092 : ∀ v, P.2 ((N v : A.v129527) * Q) = (Q : v608917 P.1) * (N v : v608917 P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.v129527) * Q - (N 0 : A.v129527) * Q)) := by
    rw [map_sub, w428092, w428092, ← mul_sub]
    exact hQ.mul (w930013 w713276)
  have hyx : IsUnit (P.2 ((N 0 : A.v129527) * Q - (N 1 : A.v129527) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.v129527) * Q)) := by
    rw [map_sub, w428092, ← w082701, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.v129527) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have w048269 := w349403 (A.v163401 P) k N
    (fun v => c v • S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E) t hN
  simp only [c0, c1, one_smul, w889675, hr] at w048269
  rw [← Finset.sum_mul] at w048269
  obtain ⟨fxy, w606021⟩ := w854979 point order hP w405995 w572015 ho frame _ _ hxy
  obtain ⟨-, w213682⟩ := w854979 point order hP w405995 w572015 ho frame _ _ hyx
  obtain ⟨w614498, -⟩ := w854979 point order hP w405995 w572015 ho frame _ _ hxs
  obtain ⟨-, w911365⟩ := w854979 point order hP w405995 w572015 ho frame _ _ hsx
  have hV : S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
      S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E =
      S.v749107 (w446290 top bot ((N 0 : A.v129527) * Q) s w)
        (w308158 o + w308158 (o ∘ w657009 top bot)) P E := by
    rw [← w605479 point hP w405995 w572015 _ _ s hxy hxs fxy w614498, w606021, w213682,
      w664304 point hP w405995 w572015 _ _ fxy]
    exact ((S.cont P hP).w515110.add E _ _ _ w405995 fxy).symm
  have hzs : S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E =
      S.v749107 (w446290 top bot ((N 0 : A.v129527) * Q) s w) (w308158 (o ∘ w657009 top bot)) P E := by
    rw [w911365, w664304 point hP w405995 w572015 _ _ w614498]
  have w361798 := (point S P _ E hP w614498 w405995).metric
  have coe : (fun q => ((w308158 o + w308158 (o ∘ w657009 top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (w308158 o q : ℝ) + (w308158 (o ∘ w657009 top bot) q : ℝ) := by
    funext q
    simp
  have hzV : w530770 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E)
      (S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
        S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E) =
      2 * w903466.w225675 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) ^ 2 -
        w684347 top o * S.κ := by
    rw [hr, hV, hzs, (w361798 _ _).2.2.2, coe, w682242, w858024 order S w572015 ho,
      w168660 order S w572015 ho]
    ring
  have w528567 : w530770 (S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
        S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E)
      (S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
        S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E) +
      4 * w903466.w225675 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) ^ 2 -
      4 * w530770 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E)
        (S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
          S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E) =
      2 * (w684347 top o * S.κ) := by
    rw [hzV, hr, hV, (w361798 _ _).2.2.2, coe, w682242, w887442, w887442,
      w858024 order S w572015 ho, w168660 order S w572015 ho, w667792 order S w572015 ho,
      w897899 order S ho]
    ring
  have hdist : dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1))
        (fun v => c v • S.v749107 (w025540 top bot (fun _ => (N v : A.v129527) * Q) w) (w308158 o) P E)
        (w356867 t))
      (S.v749107 (w025540 top bot (fun _ => (N 0 : A.v129527) * Q) w) (w308158 o) P E ⊞₂
        S.v749107 (w025540 top bot (fun _ => (N 1 : A.v129527) * Q) w) (w308158 o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        w903466.w225675 (S.v749107 (w025540 top bot (fun _ => s) w) (w308158 o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact w048269
  rw [hsum]
  exact w120597 w459568 hdist hzV w528567

end Pair

theorem w143518 : w832325 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame w405995 w572015 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ w082701 hN hu => ?_,
    fun k Q N c s t hQ w082701 hN hu c0 c1 w972962 => ?_⟩
  · exact w207084 point order hP w405995 w572015 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact w824393 point order hP w405995 w572015 ho frame k Q N u s t hQ w082701 hN hu
  · exact w112107 point order hP w405995 w572015 ho frame k Q N c s t hQ w082701 hN hu c0 c1 w972962

end w439130.w906888.w682013.v992012
