import P.M30945
import P.M56490
import P.M89906

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial w228282.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open w056784 (w334230 w804152 v080436 w863139)
open w299695 (E)
attribute [local irreducible] w299695.E w299695.w731930

def w074837 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, w869835 c T → w668408 𝔥 T → w117227 𝔥 N →
  ∃ h : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    v015092 𝔥 = Submodule.span ℂ (Set.range fun k => toC (v886128 (h k)))

def w216463 (a b R : ℕ) : ℕ := w299695.w731930 (a + 40) (b + a + E 9 R)
theorem w295311 (cn : w804152) {M R : ℕ} (w568345 : v080436 6 g M) (w785716 : w863139 g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (w300491 (g + r))) (v : w300491 (g + r) → ι → ℤ) (f : β → MvPolynomial (w247873 g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ v297605 (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, w299695.w042895 Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, w056784.w623087 R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (v676901 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    w216463 (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → w300491 (g + r)) (d : ℂ → ι → ℂ), w481202 T ∧ w750543 d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ w890648 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (v676901 (T t))) (Q l) = 0 :=
  cn g M w568345 r R w785716 δ e ι L β Y S v f Q
attribute [local irreducible] w216463

theorem w096927 (G : w486896) (l : w326116) (cn : w804152) {M R₀ δ m e : ℕ} (w568345 : v080436 6 g M) (w785716 : w863139 g r M R₀) {𝔲 : Sub r}
    {D : v974137 g r M 𝔲} (ha : D.w851393) {W : Set (w300491 (g + r))} {β : Type} {f : β → MvPolynomial (w247873 g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ w982834 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : w074837 (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : w300491 (g₁ + r₁)}
    (hs : w869835 c s) {k N : ℕ} {Y : ℝ} (w223984 : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (w300491 (g + r))}
    (hS : ∀ p ∈ S, (w334230 p ∧ w869835 c p) ∧ p ∈ W ∧ D.w293545 (D.v657442 p) = k ∧ ∃ 𝔥, w668408 𝔥 (w228578 s p) ∧ w117227 𝔥 N ∧
      w439201 (v015092 𝔥) (w228578 s p) = μ ∧ w928543 (v015092 𝔥) (w228578 s p) = μ' ∧ ∀ T ∈ w982834 g r, w668408 𝔥 (w228578 s T) → T ∈ D.v657442 p)
    (hC : w216463 (Fintype.card (w218667 (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → w300491 (g + r), T 0 ∈ S ∧ w481202 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, w496948 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) → w890648 (1 + w457948 (𝔩 ⊓ w240665 𝔲 (T 0)) (T 0)) (w536605 T) := by
  classical
  obtain ⟨L, R, w214359, hR⟩ := w080310 (g₁ + g + (r₁ + r)) μ μ' (w613553 (g₁ + g + (r₁ + r)) × w613553 (g₁ + g + (r₁ + r)))
  have rk := (l.w098096 (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.w055765 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 w560602 w531508 using fun p hp => (hS p hp).2.2.2
  choose! H w747348 w583709 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, w996675 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = v015092 (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (w583709 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (v676901 (w228578 s p))) (R i) = 0) →
      w668408 (𝔥 p') (w228578 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', w560602 p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (w218667 (g₁ + g + (r₁ + r)) ⊕ v297605 (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (v676901 T)) q = Sum.elim d (v676901 (w228578 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [w228578, v676901]⟩, ⟨0, by simp [w228578, v676901]⟩, ⟨0, by simp [w228578, v676901]⟩,
      ⟨X (.inr (i, j)), by simp [w228578, v676901]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (v676901 T)) (bind₁ q (R i)) = eval (Sum.elim d (v676901 (w228578 s T))) (R i) := fun d T i => by
    simp only [w979088, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, w905775, w383179, w550517, w421463⟩ := w295311 cn w568345 w785716 δ e (w218667 (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) w223984) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (w829585 (w214359 i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (w560602 p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast w747348 p hp x.1 x.2.1 x.2.2) w223984⟩) hC
  clear hC cn w785716 w568345 w223984 w747348 ms dq w214359 hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have w858088 := fun t ht i => (ev _ _ i).symm.trans ((w421463 t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (w421463 t ht).1, w550517, fun 𝔩 e1 e2 =>
    w988986 G c2 c1.1 w383179 (U := w481299 (𝔩 ⊓ w240665 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← w905775]; exact w858088 0 z0 i
  obtain ⟨𝔨, g2, w731638, w969539⟩ := (l.w055765 g₁ r₁ g r).2.2.1 _ _ _ g1
  have w120277 := v974137.w090634 l ha (hS _ hp).1.1.1
  have w393090 := v974137.w090634 l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at w120277
  rw [(hS _ hp').2.2.1] at w393090
  rw [((l.w077218 g r _ _ e1).2.2.2.1 _ ((((l.w556812 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.w831843 l)).2.2.1]
  refine ⟨w436666 l h e1 e2, w703946 G l D g2 (hS _ hp').1.1.1 (fun T hT => w531508 p' hp' T hT.1 (w731638.le hT)) (w393090.symm.trans w120277)
    ((w969539 Δ).2 (w238736 _ _ ?_))⟩
  obtain ⟨w456038, -, w475049, w303567⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((w456038 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (w228578 0 Δ) (fun i => by
      rw [← w905775]
      exact w907004 h s (R i) fun t ht => w858088 t ht i) _ g1.2.2 w475049
  rwa [w303567, Submodule.smul_mem_iff _ (by simp)] at this

end w228282.w334846
