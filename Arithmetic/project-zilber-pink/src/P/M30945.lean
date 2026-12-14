import P.M31021
import P.M62279
import P.M02817
import P.M26660

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w186924 {g₁ r₁ : ℕ} {T : w300491 (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (w573246 g₁ r₁ g r (.inl i)) (w573246 g₁ r₁ g r (.inr j)) = 0) : T = w228578 (T.submatrix
      (w573246 g₁ r₁ g r ∘ .inl) (w573246 g₁ r₁ g r ∘ .inl)) (T.submatrix (w573246 g₁ r₁ g r ∘ .inr) (w573246 g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j <;>
    simp [o, o', w228578]
theorem w907004 {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → w300491 (g + r)} {Δ : w300491 (g + r)} (h : w477691 d U Δ)
    (s : w300491 (g₁ + r₁)) : w477691 d (fun t => w228578 s (U t)) (w228578 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ v297605 (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (v676901 T)) q =
      Sum.elim (d t) (v676901 (w228578 s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (w573246 g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w573246 g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [w228578, v676901]⟩, ⟨0, by simp [w228578, v676901]⟩, ⟨0, by simp [w228578, v676901]⟩,
      ⟨X (.inr (i, j)), by simp [w228578, v676901]⟩]
  simpa only [w979088, hq, w058403] using h (bind₁ q P) fun t ht => by simpa only [w979088, hq] using hP t ht
theorem w238736 {n : ℕ} (𝔥 : Lie n) (T : w300491 n) :
    Submodule.span ℂ ((fun A : v460876 n ℂ => w805591 T * A * w073643 T) '' v015092 𝔥) ≤ w481299 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem w315897 (b : w920562) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c₀ 𝒯) {𝔲 : Sub r} {D : v974137 g r M 𝔲}
    {V : Set (w300491 (g + r))} (hV : F.v556251 (w982834 g r) D.w357546 V) {Z : w380327 g r M 𝔲} {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, w780697⟩ := ((((b.w946606 g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨w780697.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, w991243, -, rfl⟩ := u1 hf
    exact h P n w991243 fun T hT => (w780697.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← w011656, ← w011656, hT.2.2, sub_self]
    rwa [map_sub, ← w011656, ← w011656, sub_eq_zero] at this

theorem w829193 (G : w486896) (l : w326116) (k : w582045) (b : w920562) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hg : w767388 g M c₀ 𝒯) {𝔲 : Sub r} {D : v974137 g r M 𝔲} (ha : D.w851393) {V : Set (w300491 (g + r))}
    (hV : F.v556251 (w982834 g r) D.w357546 V) (Z : w380327 g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : w300491 (g₁ + r₁), w869835 c s → ∀ (k N : ℕ) (S : Finset (w300491 (g + r))), 1 ≤ N →
      (∀ p ∈ S, w869835 c p ∧ p ∈ V ∩ Z.Z ∧ D.w293545 (D.v657442 p) = k ∧ ∃ 𝔥, w668408 𝔥 (w228578 s p) ∧ w117227 𝔥 N ∧ w439201 (v015092 𝔥) (w228578 s p) = μ ∧
        w928543 (v015092 𝔥) (w228578 s p) = μ' ∧ ∀ T ∈ w982834 g r, w668408 𝔥 (w228578 s T) → T ∈ D.v657442 p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → w300491 (g + r), T 0 ∈ S ∧ w481202 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, w496948 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ v460018 𝔩 (T 0)) → w890648 (1 + w457948 (𝔩 ⊓ w240665 𝔲 (T 0)) (T 0)) (w536605 T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := w228561 b M0 (b.w860498 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := v319415 k (g₁ + g + (r₁ + r)) μ μ' (w613553 (g₁ + g + (r₁ + r)) × w613553 (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.w576602 (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, w962180⟩ := (l.w098096 (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, w130284⟩ := b.w458029 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((w613553 (g₁ + g + (r₁ + r)) ×
    w613553 (g₁ + g + (r₁ + r))) × w613553 (g₁ + g + (r₁ + r)) × w613553 (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((w613553 (g₁ + g + (r₁ + r)) × w613553 (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S w966260 hS hC => ?_⟩
  obtain ⟨f, f1, f2, w207706⟩ := hf s hs.1
  have red := fun p hp => ((l.w055765 g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 w560602 w531508 using fun p hp => (hS p hp).2.2.2
  choose! H Λ w747348 w583709 w462446 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 w966260
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have w822701 : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := w573246 g₁ r₁ g r
  have pr : ∀ p, (w228578 s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [w228578, σ]
  have off : ∀ p i j, v676901 (w228578 s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [w228578, σ, v676901]
  have dt : ∀ p ∈ S, w996675 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = v015092 (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (w583709 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (v676901 (w228578 s p))) (R i) = 0) →
      w668408 (𝔥 p') (w228578 s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', w560602 p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, w915672, w905775, w383179, ⟨t₀, w550517, w548892⟩, w421463⟩ := w130284 _ (S.image (w228578 s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (w223984.trans w822701) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (w560602 p hp).le⟩,
        fun x => (y2 _ (w747348 p hp _ _ _).1).trans w822701⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, w877365, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (w747348 p' hp' _ _ _).2).trans w822701, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((w462446 p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, w247127, w187560⟩ := w962180 _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := w345936 (Y := fromBlocks 0 (w228578 s p) 0 0 - W) (fun i j => y2 _ (w747348 p' hp' x i j).2)
          fun i j => (w187560 i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (w462446 p' hp' W).1 w247127 x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := w228578 s) _ fun p q e => by rw [← pr p, e, pr], w501625, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear w130284 ms w962180 hC f1 f2 hf hδ w747348 w462446 y2 w822701 h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at w905775 w421463
  obtain ⟨U', U, w593814, w531433, w644158, rfl, d1⟩ : ∃ U' U, w750543 (w536605 U') ∧ w750543 (w536605 U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = w228578 (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [w915672, w228578, σ], by ext i j; simp [w915672, w228578, σ],
      fun t ht => w186924 (c1.2 t ht).1 (w421463 t ht).2.2⟩
  have d2 := fun t ht => ((l.w055765 g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => w207706 _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (w421463 t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = w228578 s (U t) := fun t ht => by
    rw [d1 t ht, w751479 w593814 (fun t ht => (d3 t ht).1) t ht, w644158]
  refine ⟨U, hp, ⟨w531433, fun t ht => (d2 t ht).2⟩, fun t ht => w315897 b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, w550517, fun h => w548892 (by rw [d1 t₀ w550517, h])⟩, fun 𝔩 e1 e2 => w988986 G c2 w531433 w383179 (U := w481299 (𝔩 ⊓ w240665 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← w905775, ← w915672]; exact (w421463 0 z0).2.1 i
  obtain ⟨𝔨, g2, w731638, w969539⟩ := (l.w055765 g₁ r₁ g r).2.2.1 _ _ _ g1
  have w120277 := v974137.w090634 l ha (hS _ hp).1.1
  have w393090 := v974137.w090634 l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at w120277
  rw [(hS _ hp').2.2.1] at w393090
  rw [((l.w077218 g r _ _ e1).2.2.2.1 _ ((((l.w556812 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.w831843 l)).2.2.1]
  refine ⟨w436666 l h e1 e2, w703946 G l D g2 (hS _ hp').1.1 (fun T hT => w531508 p' hp' T hT.1 (w731638.le hT)) (w393090.symm.trans w120277)
    ((w969539 Δ).2 (w238736 _ _ ?_))⟩
  obtain ⟨w456038, -, w475049, w303567⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((w456038 _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (w228578 0 Δ) (fun i => by
      rw [← w905775]
      exact w907004 h s (R i) fun t ht => by simpa only [← d1 t ht] using (w421463 t ht).2.1 i) _ g1.2.2 w475049
  rwa [w303567, Submodule.smul_mem_iff _ (by simp)] at this
end N
end w228282
