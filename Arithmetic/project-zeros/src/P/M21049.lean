module

public import P.M91226
public import P.M09338
public import P.M00668
public import P.M75583

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w788262 {g : w566519} {n R : ℕ} {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : w944255 g n R w501155 ϑ) :
    C.w740982 0 = 0 := by
  funext τ k μ
  show (C.S 0 τ).w321324 k μ = 0
  unfold v088177.w321324
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.w559472 τ i, if_neg (by omega)]

theorem w961586 {w : w178017 L} {sc : w816080} {w229224 : ℕ} {B : ℝ} (ℛ : v476373 w sc w229224 B) (a : w354910 L)
    {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : w131897 → 𝓞 L) :
    ℛ.w293067 a q (fun o => w909024 (w.v072991 1) q (y o)) = ℛ.w293067 a q' (fun o => w909024 (w.v072991 1) q' (y o)) := by
  subst hq
  rfl

theorem w262678 {w : w178017 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (t : 𝓞 L) :
    w136914 (w.v072991 1) (w909024 (w.v072991 1) q t) = w136914 (w.v072991 1) (w909024 (w.v072991 1) q' t) := by
  subst hq
  rfl

theorem w962088 {w : w178017 L} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q') (y : w131897 → 𝓞 L)
    (hu : w369767 fun o => w909024 (w.v072991 1) q' (y o)) : w369767 fun o => w909024 (w.v072991 1) q (y o) := by
  subst hq
  exact hu

theorem w093698 {w : w178017 L} (G : w865716 (w.v072991 1) w.w809109) (top : w131897 → 𝓞 L) {k : ℕ} (hk : k < G.n) :
    (fun o => w136914 (w.v072991 1) (w909024 (w.v072991 1) (G.w990750 k) (G.small top k o))) = G.small top k := by
  funext o
  obtain ⟨d, hd⟩ : ∃ d, G.n - k = d + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : G.n - (d + 1) = k := by omega
  simp only [w865716.small, hd, w865716.w698976]
  rw [w262678 (w := w) (show G.w990750 k = G.w990750 (G.n - (d + 1)) by rw [hk']), w147857]

variable {w : w178017 L} {sc : w816080} {w229224 : ℕ} {B : ℝ}

theorem w462598 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) (a : ℕ → w354910 L) (w827376 : ℕ → ℕ)
    [∀ j, NeZero (w827376 j)] {v v' : ℕ → w131897 → 𝓞 L} (w573381 : ∀ j < G.n, v j = v' j) (h : ℕ) :
    w420236 ℛ G a w827376 v h = w420236 ℛ G a w827376 v' h := by
  unfold w420236 w381257
  refine congrArg (List.foldr _ _) (List.map_congr_left fun j hj => ?_)
  rw [w573381 j (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem w585052 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) {c : ℕ} {g : w566519} {p₀ : v921748 L}
    {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ} (C : w944255 g m G.n w501155 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n)
    (hF : w947575 w G c (w816080.depth sc m) g p₀ w501155) (hT : ∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r))
    (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)] (v : ℕ → w131897 → 𝓞 L)
    (hA : ∀ j < G.n, w668408 w sc m (G.w990750 j) ∧ w668408 w sc m (w827376 j))
    (hU : ∀ j < G.n, w369767 fun o => w909024 (w.v072991 1) (w827376 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => w136914 (w.v072991 1) (w909024 (w.v072991 1) (w827376 j) (v j o))) = v j)
    {k h : ℕ} (hk : k < G.n) (h1 : k ≤ h) (h2 : h ≤ k + 1) :
    w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 v k (G.w072609 v h k))
      (w420236 ℛ G C.w740982 w827376 v h) := by
  obtain ⟨σ, hσ⟩ := w755770.w916380 (Finset.range G.n)
  have w203449 : ∀ i, σ i < G.n := fun i => Finset.mem_range.1 (w755770.w814385 hσ i)
  let q : Fin (Finset.range G.n).card → ℕ := fun i => if σ i < h then G.w990750 (σ i) else w827376 (σ i)
  haveI w190203 : ∀ i, NeZero (q i) := fun i => by
    show NeZero (ite _ _ _)
    split <;> infer_instance
  let X : ∀ i, w131897 → w778835 w.D (q i) := fun i o => w909024 (w.v072991 1) (q i) (G.w072609 v h (σ i) o)
  have w329077 : ∀ i, (fun o => w136914 (w.v072991 1) (X i o)) = G.w072609 v h (σ i) := by
    intro i
    funext o
    show w136914 (w.v072991 1) (w909024 (w.v072991 1) (q i) (G.w072609 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [w262678 (show q i = G.w990750 (σ i) from if_pos hi)]
      simp only [w865716.w072609, if_pos hi, w147857]
    · rw [w262678 (show q i = w827376 (σ i) from if_neg hi)]
      simp only [w865716.w072609, if_neg hi]
      exact congrFun (hiv _ (w203449 i)) o
  have hunif : ∀ i, w369767 (X i) := by
    intro i
    show w369767 fun o => w909024 (w.v072991 1) (q i) (G.w072609 v h (σ i) o)
    by_cases hi : σ i < h
    · refine w962088 (show q i = G.w990750 (σ i) from if_pos hi) _ ?_
      have e : (fun o => w909024 (w.v072991 1) (G.w990750 (σ i)) (G.w072609 v h (σ i) o)) = G.X (σ i) := by
        funext o
        simp only [w865716.w072609, if_pos hi, w147857]
      rw [e]
      exact G.w522353 (w203449 i)
    · refine w962088 (show q i = w827376 (σ i) from if_neg hi) _ ?_
      simp only [w865716.w072609, if_neg hi]
      exact hU _ (w203449 i)
  have hadm : ∀ i, w668408 w sc m (q i) := fun i => by
    show w668408 w sc m (ite _ _ _)
    split
    · exact (hA _ (w203449 i)).1
    · exact (hA _ (w203449 i)).2
  have hcard : (Fintype.card (Fin (Finset.range G.n).card) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin, Finset.card_range]
    have hD : (1 : ℝ) ≤ Fintype.card w.D := by
      haveI := (w.v072991 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have h0 : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T := hF.card_le
    have w143865 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have key := ℛ.w973593 m (fun i => C.w740982 (G.n - σ i)) q X (fun _ => 1) hcard
    (fun i => hT _ (Nat.sub_le _ _)) hadm hunif (fun _ => le_rfl)
  have w167635 : (w381257 Finset.univ fun i => (1 : ℝ≥0) • ℛ.w293067 (C.w740982 (G.n - σ i)) (q i) (X i)) =
      w420236 ℛ G C.w740982 w827376 v h := by
    show _ = w381257 (Finset.range G.n) fun j => if j < h then ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (G.X j)
      else ℛ.w293067 (C.w740982 (G.n - j)) (w827376 j) fun o => w909024 (w.v072991 1) (w827376 j) (v j o)
    rw [w755770.w657532 hσ]
    congr 1
    funext i
    simp only [one_smul, Function.comp]
    show ℛ.w293067 (C.w740982 (G.n - σ i)) (q i) (fun o => w909024 (w.v072991 1) (q i) (G.w072609 v h (σ i) o)) = _
    by_cases hi : σ i < h
    · rw [if_pos hi, w961586 ℛ _ (show q i = G.w990750 (σ i) from if_pos hi)]
      congr 1
      funext o
      simp only [w865716.w072609, if_pos hi, w147857]
    · rw [if_neg hi, w961586 ℛ _ (show q i = w827376 (σ i) from if_neg hi)]
      congr 1
      funext o
      simp only [w865716.w072609, if_neg hi]
  rw [← w167635]
  refine w409130.w327341 (fun i => G.v558972 k hk (σ i)) ?_ ?_ ?_ ?_ ?_ key
  · intro i j hij
    exact w755770.w241888 hσ (G.w957760 hk (w203449 i).le (w203449 j).le hij)
  · intro i τ
    show C.w740982 (G.n - G.w023968 k (G.v558972 k hk (σ i))) τ = (1 : ℝ≥0) • C.w740982 (G.n - σ i) τ
    rw [G.w979774 hk (w203449 i).le, one_smul]
  · intro α hα τ
    show C.w740982 (G.n - G.w023968 k α) τ = 0
    by_cases hlt : G.w023968 k α < G.n
    · exfalso
      obtain ⟨i, hi⟩ := w755770.w807667 hσ (Finset.mem_range.2 hlt)
      exact hα i (by rw [hi, G.w504140 hk α hlt])
    · rw [show G.n - G.w023968 k α = 0 by omega, w788262]
      rfl
  · intro p
    rw [w816080.w495889 hm1 hmn]
    exact (C.S _ _).w984150 fun i => C.w079639 _ _ i
  · intro i
    rw [G.w313476 v hk h1 h2 (w203449 i).le]
    exact (w329077 i).symm

theorem w199566 (ℛ : v476373 w sc w229224 B) (G : w865716 (w.v072991 1) w.w809109) {c : ℕ} {g : w566519} {p₀ : v921748 L}
    {cp : v916385 w.toExt} (S : w379801 w.tov166225 cp p₀) {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {m : ℕ} {ϑ : ℝ}
    (C : w944255 g m G.n w501155 ϑ) (hm1 : 1 ≤ m) (hmn : m ≤ sc.n) (hF : w947575 w G c (w816080.depth sc m) g p₀ w501155)
    (hT : ∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) (w827376 : ℕ → ℕ) [∀ j, NeZero (w827376 j)] (v : ℕ → w131897 → 𝓞 L)
    (hA : ∀ j < G.n, w668408 w sc m (G.w990750 j) ∧ w668408 w sc m (w827376 j))
    (hU : ∀ j < G.n, w369767 fun o => w909024 (w.v072991 1) (w827376 j) (v j o))
    (hiv : ∀ j < G.n, (fun o => w136914 (w.v072991 1) (w909024 (w.v072991 1) (w827376 j) (v j o))) = v j)
    (w267844 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 v k (w.w623945 1 (G.X k))) x →
      w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 v k (v k)) x' →
      dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist (S.v885041 (g.β.toNNReal • w420236 ℛ G C.w740982 w827376 v 0)) (S.v885041 (g.β.toNNReal • w420236 ℛ G C.w740982 w827376 v G.n)) ≤
      G.n * g.β / sc.T := by
  rw [mul_div_assoc]
  refine w118989 S g.β.toNNReal ℛ G C.w740982 w827376 v (g.β / sc.T) fun k hk => ?_
  have hx := w585052 ℛ G C hm1 hmn hF hT w827376 v hA hU hiv hk (Nat.le_succ k) le_rfl
  have hx' := w585052 ℛ G C hm1 hmn hF hT w827376 v hA hU hiv hk le_rfl (Nat.le_succ k)
  have e1 : G.w072609 v (k + 1) k = w.w623945 1 (G.X k) := by
    simp only [w865716.w072609, if_pos (Nat.lt_succ_self k)]
  have e2 : G.w072609 v k k = v k := by simp only [w865716.w072609, lt_irrefl, if_false]
  rw [e1] at hx
  rw [e2] at hx'
  rw [dist_comm]
  exact w267844 k hk _ _ hx hx'

end w920300.v705012.w552089

namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w878204 (c : ℕ) (w : w178017 L) (cp : v916385 w.toExt) (p₀ : v921748 L)
    (S : w379801 w.tov166225 cp p₀) (sc : w816080) (g : w566519) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (G : w865716 (w.v072991 1) w.w809109) (m : ℕ)
    (C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (w229224 : ℕ) (B : ℝ) (ℛ : v476373 w sc w229224 B) :
    1 ≤ m → m ≤ sc.n → w947575 w G c (w816080.depth sc m) g p₀ w501155 → (∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) →
    (∀ k < G.n, w668408 w sc m (G.w990750 k) ∧ w668408 w sc m (G.M k)) →
    ((∀ k < G.n, ∀ x x' : w.W.M.F, w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 G.w641148 k (w.w623945 1 (G.X k))) x →
        w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 G.w641148 k (G.w641148 k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.v885041 (g.β.toNNReal • w854494 ℛ G C.w740982)) (S.v885041 (g.β.toNNReal • w716325 ℛ G C.w740982)) ≤
        G.n * g.β / sc.T) ∧
    ∀ w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) →
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    (∀ k < G.n, ∀ x x' : w.W.M.F, w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 (w087194 w G c' w829812) k (w.w623945 1 (G.X k))) x →
        w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 (w087194 w G c' w829812) k ((w087194 w G c' w829812) k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) →
      dist (S.v885041 (g.β.toNNReal • w420236 ℛ G C.w740982 G.w990750 (G.small (w625435 w c' w829812)) 0))
          (S.v885041 (g.β.toNNReal • w716325 ℛ G C.w740982)) ≤ G.n * g.β / sc.T := by
  intro hm1 hmn hF hT hA
  refine ⟨fun w267844 => ?_, fun w829812 w666257 c' hc' w267844 => ?_⟩
  · rw [← w026325 ℛ G C.w740982, ← w492127 ℛ G C.w740982 G.M G.w641148]
    exact w199566 ℛ G S C hm1 hmn hF hT G.M G.w641148 hA (fun j hj => G.w792467 hj.le)
      (fun j hj => G.w058114 hj.le) w267844
  · have e : ∀ j < G.n, w087194 w G c' w829812 j = G.small (w625435 w c' w829812) j := fun j hj => by
      unfold w087194
      rw [if_neg hj.ne]
    rw [w462598 ℛ G C.w740982 G.w990750 (fun j hj => (e j hj).symm) 0, ← w492127 ℛ G C.w740982 G.w990750 (w087194 w G c' w829812)]
    refine w199566 ℛ G S C hm1 hmn hF hT G.w990750 (w087194 w G c' w829812) (fun j hj => ⟨(hA j hj).1, (hA j hj).1⟩)
      (fun j hj => ?_) (fun j hj => ?_) w267844
    · rw [e j hj]
      exact (w834876.1 (w878412.w301637 w G w829812 w666257 c')).1 ⟨j, hj⟩
    · rw [e j hj]
      exact w093698 G (w625435 w c' w829812) hj

end w920300.v705012.w552089
