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

theorem w902032 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → v297605) (q : V) :
    (w819932 F.tov412880 y).w167355 T wt + ((w844658 fun v : (insert q S : Finset V) => y v) - w844658 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (w819932 F.tov412880 y).w167355 (w692556 {u} q c T) fun v a => wt v a.1 := by
  have w313712 {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v w573381 v' hv'
    rw [mem_singleton.1 w573381, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine w315049.w784391 _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : v949032 (v804236 (fun _ a => a) T n τ) (v036057 T wt n b) := by
    refine w261423 (fun v a => w161023 a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (w509279 hz).1
    rw [w033886, ite_eq_left hz, v036057, ite_eq_left fun v => (hz v).v017624 (wt v)]
  have w469651 := hres.v915263 hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := w583283 F ρ' (v036057 T wt n b) w469651 (fun g x => by simp [v036057, w857491, ρ', hT, hw]) S
    (fun v w573381 x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (w819932 F.tov412880 y).w416846 ((w086695 (singleton_nonempty u) (w313712 T c) q).v915263 h0)
      (fun v a => wt v a.1)
      ((w086695 (c := c') (singleton_nonempty u) (w313712 _ c') q).v915263 w469651)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [w251915]
        simp only [w692556, v036057, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.v163401 hres y
    have h4 : w287727 wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [w250731] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' w573381]
      · rw [Function.update_of_ne h]
    have w683248 (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v w573381 (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [v036057, w857491, hwt, w683248]

variable (F : Flat) (a : w930260) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → v297605)

open Classical in
def w478748 (D : Finset Q) (z : ∀ v, (a.w426217 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def w808725 (S : Finset a.V) (D : Finset Q) : Finset (a.w426217 v₀ c q).V := S.disjSum D

theorem w587317 (z : ∀ v, (a.w426217 v₀ c q).X v) : (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  have : (a.w426217 v₀ c q).v764731 z = ∑ v : a.V ⊕ Q, (a.w426217 v₀ c q).wt v (z v) + a.w579066 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.w579066) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem w384802 : w478748 a v₀ c q univ = (a.w426217 v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem w302938 (D : Finset Q) (p : Q) (z : ∀ v, (a.w426217 v₀ c q).X v) : w478748 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then w478748 a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem w195063 (S : Finset a.V) (D : Finset Q) (p : Q) :
    w808725 a v₀ c q S (insert p D) = insert (.inr p) (w808725 a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem w034950 (S : Finset a.V) :
    (w844658 fun v : w808725 a v₀ c q S ∅ => (a.w426217 v₀ c q).y v) = w844658 fun v : S => a.y v := by
  refine w119177 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, w573381⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 w573381⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 w573381) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem w487173 (S : Finset a.V) :
    (w844658 fun v : w808725 a v₀ c q S univ => (a.w426217 v₀ c q).y v) = w844658 (Sum.elim (fun v : S => a.y v) q) := by
  refine w119177 _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, w573381⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 w573381⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem w498669 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.v155653 ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q D)) := by
  classical
  refine v155653.w416153 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (w587317 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem w100120 (h0 : a.T ≠ 0) (D : Finset Q) : w478748 a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  v155653.v915263 (w498669 a v₀ c q D fun _ _ => c (x v₀)) h0

theorem w530466 : a.v155653 (a.w426217 v₀ c q) := by
  have := w498669 a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [w384802] at this

theorem w981511 : ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q ∅)).v155653 a :=
  v155653.w932081 (a := (a.w426217 v₀ c q).w488279 (w478748 a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (w587317 a v₀ c q z).le

def w515304 (D : Finset Q) : ℝ := ((a.w426217 v₀ c q).w488279 (w478748 a v₀ c q D)).w830936 F

theorem w128354 (h0 : a.T ≠ 0) : w515304 F a v₀ c q ∅ = a.w830936 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (v155653.w015842 F (w981511 a v₀ c q) (w100120 a v₀ c q h0 ∅))
    (v155653.w015842 F (w498669 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem w101381 : w515304 F a v₀ c q univ = (a.w426217 v₀ c q).w830936 F := by
  rw [w515304, w384802]
  rfl

variable (c : ∀ v, a.X v → M)

def v049779 : ∀ v, (a.w426217 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem w838424 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : w515304 F a v₀ (c v₀) q (insert p D) ≤ w515304 F a v₀ (c v₀) q D +
      ((w844658 fun v : w808725 a v₀ (c v₀) q S (insert p D) => (a.w426217 v₀ (c v₀) q).y v) -
        w844658 fun v : w808725 a v₀ (c v₀) q S D => (a.w426217 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ w808725 a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have w833458 (z) (hz : w478748 a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ w808725 a v₀ (c v₀) q S D, v049779 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := w994930 F.tov412880 (w100120 a v₀ (c v₀) q h0 D) (a.w426217 v₀ (c v₀) q).y (a.w426217 v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (v049779 a v₀ q c) (fun z hz u hu v w573381 => (w833458 z hz u hu).trans (w833458 z hz v w573381).symm) (.inr p)
  have h2 := (w819932 F.tov412880 (a.w426217 v₀ (c v₀) q).y).w471691
    (T := w692556 (w808725 a v₀ (c v₀) q S D) (.inr p) (v049779 a v₀ q c) (w478748 a v₀ (c v₀) q D))
    (fun v x => (x, v049779 a v₀ q c v x)) (fun z => ?_) (w100120 a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.w426217 v₀ (c v₀) q).wt) (wt := fun v x => (a.w426217 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [w385255, w385255, ← w195063] at h1
    exact (add_le_add_left (h2.trans h1) a.w579066).trans_eq (add_right_comm ..)
  · rw [w302938]
    by_cases hz : w478748 a v₀ (c v₀) q D z = 0
    · simp only [w692556, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (w833458 z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem w269400 (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.w426217 v₀ (c v₀) q).w830936 F ≤ a.w830936 F +
      (w844658 (Sum.elim (fun v : S => a.y v) q) - w844658 fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : w515304 F a v₀ (c v₀) q D ≤ a.w830936 F +
      ((w844658 fun v : w808725 a v₀ (c v₀) q S D => (a.w426217 v₀ (c v₀) q).y v) - w844658 fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [w128354 F a v₀ _ q h0, w034950, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [w838424 F a v₀ q c h0 S hc h₀ D p]
  simpa only [w101381, w487173] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem w490421 (D : Finset Q) {p : Q} (hp : p ∉ D) : w515304 F a v₀ (c v₀) q D +
    ((w844658 fun v : w808725 a v₀ (c v₀) q univ (insert p D) => (a.w426217 v₀ (c v₀) q).y v) -
      w844658 fun v : w808725 a v₀ (c v₀) q univ D => (a.w426217 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    w515304 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ w808725 a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) w573381
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) w573381
    · exact ⟨v, fun h => w573381 (inr_mem_disjSum.2 h), rfl⟩
  have hD := w100120 a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.w426217 v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := w902032 F ρ' hD (fun g z => ?_) (wt := (a.w426217 v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (w808725 a v₀ (c v₀) q univ D) (fun v w573381 z m => ?_) (fun v w573381 m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (v049779 a v₀ q c) hc (a.w426217 v₀ (c v₀) q).y (.inr p)
  · have h2 := (w819932 F.tov412880 (a.w426217 v₀ (c v₀) q).y).w471691 (X := fun v => (a.w426217 v₀ (c v₀) q).X v × M)
      (S := w692556 {.inl v₀} (.inr p) (v049779 a v₀ q c) (w478748 a v₀ (c v₀) q D))
      (T := w478748 a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((w086695 (singleton_nonempty _) (fun x _ v w573381 v' hv' => by
        rw [mem_singleton.1 w573381, mem_singleton.1 hv']) _).v915263 hD)
      (ws := fun v x => (a.w426217 v₀ (c v₀) q).wt v x.1) (wt := (a.w426217 v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← w195063] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.w579066)
    · rw [w302938]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v w573381
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v w573381
    rfl

theorem w331915 : a.w830936 F + (w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) ≤
    (a.w426217 v₀ (c v₀) q).w830936 F := by
  have e₀ : (w844658 fun v : (univ : Finset a.V) => a.y v) = w844658 a.y :=
    w119177 _ _ (by ext; simp)
  have e₁ : w844658 (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = w844658 (Sum.elim a.y q) :=
    w119177 _ _ (by ext; simp)
  have key (D : Finset Q) : a.w830936 F +
      ((w844658 fun v : w808725 a v₀ (c v₀) q univ D => (a.w426217 v₀ (c v₀) q).y v) - w844658 a.y) *
        Real.log (Fintype.card M) ≤ w515304 F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [w128354 F a v₀ _ q h0, w034950, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [w490421 F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [w101381, w487173, e₁] using key univ
end

end w357961.v174784.w190916
