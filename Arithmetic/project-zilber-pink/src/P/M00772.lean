module

public import P.M03774
public import P.M59895
import P.M57553

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260 w633356
open Flat (w844658)

theorem w902032 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → v297605)
    (q : V) : (w819932 F.tov412880 y).w167355 T wt + ((w844658 fun v : (insert q S : Finset V) => y v) -
      w844658 fun v : S => y v) * Real.log (Fintype.card I) ≤
      (w819932 F.tov412880 y).w167355 (w692556 {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (w819932 F.tov412880 y).w784391 h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have w528673 : v949032 (v804236 (fun _ a => a) T n τ) (v036057 T wt n b) :=
    w261423 (fun v a => w161023 a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).v017624 (wt v)
      simp [w033886, v036057, hx, hs])
      fun x hx => (w509279 hx).1
  have w819175 := w528673.v915263 hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, v036057 T wt n b (Function.update x v a) =
      v036057 T wt n b x := by
    intro v w573381 x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ w573381]
      · rw [Function.update_of_ne h]
    have hp : w857491 n T (Function.update x v a) = w857491 n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v w573381]
    simp only [v036057, hs, hp]
  have h2 := w583283 F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (v036057 T wt n b) w819175 (fun g x => by simp [v036057, w857491, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, w692556 {u} q (fun v a i => c v (a i)) (v036057 T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun w573381 => hz (by
        simp only [w692556, v036057]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) w573381)
  have h3 := (w819932 F.tov412880 y).w416846
    ((w086695 (c := c) (singleton_nonempty u) (by simp) q).v915263 h0) (fun v a => wt v a.1)
    ((w086695 (singleton_nonempty u) (by simp) q).v915263 w819175)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [w251915]; simp [w692556, v036057, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.tov412880.v163401 w528673 y
  simp only [w250731] at h3 ⊢
  have h4 : w287727 wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : w930260) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → v297605)

open Classical in
def w478748 (D : Finset Q) (z : ∀ v, (a.w426217 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def w808725 (S : Finset a.V) (D : Finset Q) : Finset (a.w426217 v₀ c q).V := S.disjSum D

private theorem w329619 {D : Finset Q} {z : ∀ v, (a.w426217 v₀ c q).X v}
    (h : w478748 a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [w478748, if_neg fun h' => hn (h' p hp)])

theorem w587317 (z : ∀ v, (a.w426217 v₀ c q).X v) :
    (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  unfold w930260.v764731
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [w930260.w426217])

theorem w384802 : w478748 a v₀ c q univ = (a.w426217 v₀ c q).T := by
  funext z; simp only [w478748, w930260.w426217]; congr 1; simp

open Classical in
theorem w302938 (D : Finset Q) (p : Q) (z : ∀ v, (a.w426217 v₀ c q).X v) :
    w478748 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then w478748 a v₀ c q D z else 0 := by
  simp [w478748, ite_and]

theorem w195063 (S : Finset a.V) (D : Finset Q) (p : Q) :
    w808725 a v₀ c q S (insert p D) = insert (.inr p) (w808725 a v₀ c q S D) := by
  unfold w808725 w930260.w426217
  ext (v | v) <;> simp

theorem w034950 (S : Finset a.V) :
    (w844658 fun v : w808725 a v₀ c q S ∅ => (a.w426217 v₀ c q).y v) = w844658 fun v : S => a.y v :=
  w119177 _ _ (by ext; unfold w808725 w930260.w426217; simp [Sum.exists])

theorem w487173 (S : Finset a.V) :
    (w844658 fun v : w808725 a v₀ c q S univ => (a.w426217 v₀ c q).y v) =
      w844658 (Sum.elim (fun v : S => a.y v) q) :=
  w119177 _ _ (by ext; unfold w808725 w930260.w426217; simp [Sum.exists])

theorem w498669 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.v155653 ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q D)) := by
  refine v155653.w416153 ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (w329619 a v₀ c q h0)).symm, (w587317 a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [w329619 a v₀ c q h1 p hp, w329619 a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [w930260.w488279]
      rwa [w478748, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem w100120 (h0 : a.T ≠ 0) (D : Finset Q) : w478748 a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [w478748]
  exact ⟨fun _ _ => rfl, hx⟩

theorem w530466 : a.v155653 (a.w426217 v₀ c q) := by
  have := w498669 a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [w384802] at this

def w515304 (D : Finset Q) : ℝ := ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q D)).w830936 F

private theorem w252329 (D : Finset Q) : w515304 F a v₀ c q D =
    (w819932 F.tov412880 (a.w426217 v₀ c q).y).w167355 (w478748 a v₀ c q D) (a.w426217 v₀ c q).wt + a.w579066 := rfl

theorem w128354 (h0 : a.T ≠ 0) : w515304 F a v₀ c q ∅ = a.w830936 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q ∅)).v155653 a :=
    v155653.w932081 Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (w587317 a v₀ c q z).le
  exact le_antisymm (v155653.w015842 F h1 (w100120 a v₀ c q h0 ∅))
    (v155653.w015842 F (w498669 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem w101381 : w515304 F a v₀ c q univ = (a.w426217 v₀ c q).w830936 F := by
  rw [w515304, w384802]; rfl

variable (c : ∀ v, a.X v → M)

def v049779 : ∀ v, (a.w426217 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem w838424 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    w515304 F a v₀ (c v₀) q (insert p D) ≤ w515304 F a v₀ (c v₀) q D +
      ((w844658 fun v : w808725 a v₀ (c v₀) q S (insert p D) => (a.w426217 v₀ (c v₀) q).y v) -
        w844658 fun v : w808725 a v₀ (c v₀) q S D => (a.w426217 v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have w561876 : ∀ z, w478748 a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ w808725 a v₀ (c v₀) q S D,
      v049779 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [w478748, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact w329619 a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, w478748 a v₀ (c v₀) q (insert p D) z = w692556 (w808725 a v₀ (c v₀) q S D) (.inr p)
      (v049779 a v₀ q c) (w478748 a v₀ (c v₀) q D) fun v => (z v, v049779 a v₀ q c v (z v)) := by
    intro z
    simp only [w302938, w692556]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (w561876 z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (w819932 F.tov412880 (a.w426217 v₀ (c v₀) q).y).w471691
    (fun v x => (x, v049779 a v₀ q c v x)) hf
    (w100120 a v₀ (c v₀) q h0 _) (ws := (a.w426217 v₀ (c v₀) q).wt)
    (wt := fun v x => (a.w426217 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := w633356.w994930 F.tov412880 (S := w808725 a v₀ (c v₀) q S D) (c := v049779 a v₀ q c)
    (w100120 a v₀ (c v₀) q h0 D) (a.w426217 v₀ (c v₀) q).y (a.w426217 v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v w573381 => (w561876 x hx u hu).trans (w561876 x hx v w573381).symm)
    (.inr p)
  rw [w385255 F, w385255 F, ← w195063] at h2
  simp only [w252329]
  linarith

theorem w269400 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.w426217 v₀ (c v₀) q).w830936 F ≤ a.w830936 F +
      (w844658 (Sum.elim (fun v : S => a.y v) q) - w844658 fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← w101381, ← w487173 a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [w128354 F a v₀ _ q h0, w034950]; simp
  | @insert p D _ ih => linarith [w838424 F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem w490421 (D : Finset Q) {p : Q} (hp : p ∉ D) : w515304 F a v₀ (c v₀) q D +
    ((w844658 fun v : w808725 a v₀ (c v₀) q univ (insert p D) => (a.w426217 v₀ (c v₀) q).y v) -
      w844658 fun v : w808725 a v₀ (c v₀) q univ D => (a.w426217 v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    w515304 F a v₀ (c v₀) q (insert p D) := by
  classical
  have w847125 : ∀ x x' : ∀ v, (a.w426217 v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      w478748 a v₀ (c v₀) q D x = w478748 a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [w478748, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.w426217 v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.w426217 v₀ (c v₀) q).X v × M → (a.w426217 v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := w902032 F ρ' (w100120 a v₀ (c v₀) q h0 D) (fun g x => by
      unfold w478748
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.w426217 v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (w808725 a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') w573381 x m
      · exact (w573381 (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact w847125 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => w573381 (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) w573381 m; exacts [(w573381 (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (v049779 a v₀ q c) hc (a.w426217 v₀ (c v₀) q).y (.inr p)
  have hR := (w086695 (c := v049779 a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v w573381 => by rw [mem_singleton.1 hu, mem_singleton.1 w573381]) (.inr p)).v915263
    (w100120 a v₀ (c v₀) q h0 D)
  have hf : ∀ z, w692556 {.inl v₀} (.inr p) (v049779 a v₀ q c) (w478748 a v₀ (c v₀) q D) z =
      w478748 a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [w302938, w847125 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [w692556, v049779, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (w819932 F.tov412880 (a.w426217 v₀ (c v₀) q).y).w471691 f hf hR
    (ws := fun v x => (a.w426217 v₀ (c v₀) q).wt v x.1) (wt := (a.w426217 v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← w195063] at h1
  simp only [w252329]
  linarith

theorem w331915 : a.w830936 F + (w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) ≤
    (a.w426217 v₀ (c v₀) q).w830936 F := by
  have e1 : w844658 (Sum.elim a.y q) = w844658 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    w119177 _ _ (by ext; simp [Sum.exists])
  have e2 : w844658 a.y = w844658 fun v : (univ : Finset a.V) => a.y v := w119177 _ _ (by ext; simp)
  rw [e1, e2, ← w101381, ← w487173 a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [w128354 F a v₀ _ q h0, w034950]; simp
  | @insert p D hp ih => linarith [w490421 F a v₀ q c ρ h0 hT hw hc D hp]
end

end w357961.v174784.w190916
