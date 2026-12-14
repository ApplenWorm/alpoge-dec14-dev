module

public import P.M80458
public import P.M24918
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w920300.w541013.w807845
open w357961 w357961.w080701 w883580 w883580.Field

theorem w294598 {κ : Type} (s : Finset κ) (A : κ → w131897 → Prop) :
    v780494 (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, v780494 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (v724198.w206529 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v724198.w268309 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

def w645899 (k q : ℕ) (x : ZMod q) (u : ZMod k) : ZMod k :=
  if x.val < q / k * k then ((x.val : ℤ) : ZMod k) else u

theorem w896024 (m : ℕ) (c : ZMod (m + 1)) (a : ℕ) :
    (∑ i ∈ Finset.range (a * (m + 1)), if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0) = a := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    congr 1
    have h : ∀ i : ℕ, (((a * (m + 1) + i : ℕ) : ZMod (m + 1))) = (i : ZMod (m + 1)) := by
      intro i
      have h0 : ((m : ZMod (m + 1)) + 1) = 0 := by
        rw [← Nat.cast_succ]
        exact ZMod.natCast_self _
      push_cast
      rw [h0, mul_zero, zero_add]
    refine (Finset.sum_congr rfl fun x _ => if_congr (Q := ((x : ℕ) : ZMod (m + 1)) = c)
      ⟨fun e => (h x).symm.trans e, fun e => (h x).trans e⟩ rfl rfl).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => if ((i : ℕ) : ZMod (m + 1)) = c then 1 else 0)]
    refine (Finset.sum_congr rfl fun (x : Fin (m + 1)) _ => if_congr (Q := @Eq (ZMod (m + 1)) x c)
      ⟨fun e => (ZMod.natCast_zmod_val (n := m + 1) x).symm.trans e,
        fun e => (ZMod.natCast_zmod_val (n := m + 1) x).trans e⟩ rfl rfl).trans ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_eq_one.2 ⟨c, by ext y; simp; exact Finset.mem_singleton.symm⟩

theorem w125482 (k q : ℕ) [NeZero k] [NeZero q] (hk : k ≤ q) :
    v527728 (fun z : ZMod q × ZMod k => w645899 k q z.1 z.2) := by
  classical
  intro c
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hx : ∀ x : ZMod (n + 1), (∑ u : ZMod (m + 1), if w645899 (m + 1) (n + 1) x u = c then 1 else 0) =
      if x.val < (n + 1) / (m + 1) * (m + 1) then (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0)
      else 1 := by
    intro x
    unfold w645899
    by_cases h1 : x.val < (n + 1) / (m + 1) * (m + 1)
    · simp only [h1, ite_true, Int.cast_natCast]
      by_cases h2 : ((x.val : ℕ) : ZMod (m + 1)) = c
      · simp [h2]
      · simp only [h2, ite_false, Finset.sum_const_zero]
    · simp only [h1, ite_false]
      exact Finset.sum_ite_eq' Finset.univ c (fun _ => 1) |>.trans (by simp)
  rw [Finset.sum_congr rfl fun x _ => hx x]
  rw [show (∑ x : ZMod (n + 1), if x.val < (n + 1) / (m + 1) * (m + 1) then
      (if ((x.val : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) =
      ∑ i ∈ Finset.range (n + 1), if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1 from
    Fin.sum_univ_eq_sum_range (fun i => if i < (n + 1) / (m + 1) * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) (n + 1)]
  set a := (n + 1) / (m + 1)
  have ha : a * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ ha]
  have e1 : (∑ i ∈ Finset.range (a * (m + 1)), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = (m + 1) * a := by
    conv_rhs => rw [← w896024 m c a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left_iff.2 fun hn => absurd (Finset.mem_range.1 hi) hn]
    split_ifs <;> simp
  have e2 : (∑ i ∈ Finset.Ico (a * (m + 1)) (n + 1), if i < a * (m + 1) then
      (if ((i : ℕ) : ZMod (m + 1)) = c then m + 1 else 0) else 1) = n + 1 - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 (Finset.mem_Ico.1 hi).1))]
    simp
  rw [e1, e2]
  rw [Nat.mul_comm]
  omega

theorem w161426 {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → Type} [∀ s, Fintype (A s)]
    [∀ s, Fintype (B s)] (f : ∀ s, A s → B s) (hf : ∀ s, v527728 (f s)) :
    v527728 (fun (x : ∀ s, A s) s => f s (x s)) := by
  intro c
  have e : {x : ∀ s, A s // (fun s => f s (x s)) = c} ≃ ∀ s, {a // f s a = c s} :=
    (Equiv.subtypeEquivRight fun x => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun s a => f s a = c s))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => hf s (c s)

theorem w605858 (k q : ℕ) [NeZero k] [NeZero q] :
    (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ k := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / k * k).card ≤ (Finset.Ico (q / k * k) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨Nat.le_of_not_lt hx, ZMod.val_lt x⟩
    · intro x _ y _ h
      exact ZMod.val_injective q h
  rw [Nat.card_Ico] at h1
  have h2 := Nat.div_add_mod q k
  have h3 := Nat.mod_lt q hk
  have h4 : q / k * k = k * (q / k) := Nat.mul_comm _ _
  omega

theorem w070809 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {f : A → B} (hf : v527728 f) :
    v527728 (fun z : A × C => (f z.1, z.2)) := by
  intro c
  have e : {z : A × C // (f z.1, z.2) = c} ≃ {a // f a = c.1} :=
    { toFun := fun z => ⟨z.1.1, congrArg Prod.fst z.2⟩
      invFun := fun a => ⟨(a.1, c.2), Prod.ext a.2 rfl⟩
      left_inv := fun z => by
        obtain ⟨⟨a, b⟩, h⟩ := z
        obtain rfl : b = c.2 := congrArg Prod.snd h
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf c.1]

theorem w181760 {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : Type} [Fintype Γ] (k : ℕ) [NeZero k] (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 D (q i))
    (V : w131897 → Γ) (hk : ∀ i, k ≤ q i) (hX : w369767 (fun o => ((fun i => X i o), V o))) :
    ∃ Ê : ι → w131897 → w778835 D k, w369767 (fun o => ((fun i => Ê i o), V o)) ∧
      ∀ i, v780494 (fun o => Ê i o ≠ fun j => (((X i o j).val : ℤ) : ZMod k)) ≤ Fintype.card D * (k : ℝ) / q i := by
  classical
  obtain ⟨F, hF, w727232⟩ := w264918 (ι → D → ZMod k) (Z := fun o => ((fun i => X i o), V o)) hX.1
  have hP : w369767 (v908891 (fun o => ((fun i => X i o), V o)) F) := w250976.2 ⟨hX, hF, w727232.symm⟩
  let e : ((∀ i, w778835 D (q i)) × Γ) × (ι → D → ZMod k) ≃ (∀ p : ι × D, ZMod (q p.1) × ZMod k) × Γ :=
    { toFun := fun z => (fun p => (z.1.1 p.1 p.2, z.2 p.1 p.2), z.1.2)
      invFun := fun y => ((fun i j => (y.1 (i, j)).1, y.2), fun i j => (y.1 (i, j)).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := w063112.w523873 hP e
  have h2 := w369767.comp h1 (w070809 (C := Γ)
    (w161426 (fun (p : ι × D) (z : ZMod (q p.1) × ZMod k) => w645899 k (q p.1) z.1 z.2)
      fun (p : ι × D) => w125482 k (q p.1) (hk p.1)))
  have h3 := w063112.w523873 h2 (Equiv.prodCongr (Equiv.curry ι D (ZMod k)) (Equiv.refl Γ))
  refine ⟨fun i o j => w645899 k (q i) (X i o j) (F o i j), h3, fun i => ?_⟩
  have hsub : ∀ o, (fun j => w645899 k (q i) (X i o j) (F o i j)) ≠ (fun j => (((X i o j).val : ℤ) : ZMod k)) →
      ∃ j ∈ (Finset.univ : Finset D), ¬ (X i o j).val < q i / k * k := by
    intro o h
    by_contra hn
    push Not at hn
    exact h (funext fun j => by simp [w645899, hn j (Finset.mem_univ j)])
  refine (v724198.w344807 hsub).trans ((w294598 _ _).trans ?_)
  have w966046 : w369767 (fun o i => X i o) := w063112.w812984 (E' := V) hX
  have hj : ∀ j, v780494 (fun o => ¬ (X i o j).val < q i / k * k) ≤ (k : ℝ) / q i := by
    intro j
    let g : (∀ i, w778835 D (q i)) →+ ZMod (q i) := (Pi.evalAddMonoidHom (fun _ => ZMod (q i)) j).comp
      (Pi.evalAddMonoidHom (fun i => w778835 D (q i)) i)
    have hg : Function.Surjective g := fun z => ⟨Pi.single i (Pi.single j z), by simp [g]⟩
    have hu : w369767 (fun o => X i o j) := w369767.comp w966046 (w904530 g hg)
    rw [w063112.w134808 hu (fun x : ZMod (q i) => ¬ x.val < q i / k * k)]
    unfold w932335.v780494
    rw [ZMod.card]
    gcongr
    have := w605858 k (q i)
    convert this
  calc ∑ j ∈ (Finset.univ : Finset D), v780494 (fun o => ¬ (X i o j).val < q i / k * k)
      ≤ ∑ _j ∈ (Finset.univ : Finset D), (k : ℝ) / q i := Finset.sum_le_sum fun j _ => hj j
    _ = Fintype.card D * (k : ℝ) / q i := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end w920300.w541013.w807845

namespace w920300.w541013.w807845
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w209802 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]

theorem w362155 (E : w541013 L) (hE : E.v364617 2) : E.Z ≤ E.sc.T :=
  (le_self_pow₀ (le_trans (by norm_num) E.w472339) (by norm_num)).trans hE.2.1

theorem w208423 (E : w541013 L) (hcR : 2 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hW := E.w654594.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have w813904 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w384177 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ w813904 hcR).trans hW.2.2.2.1
  have w206306 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ w813904) w384177
  have w787792 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w983297 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ w206306 (by norm_num)).trans w787792
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.w982104) _
    exact_mod_cast (h1.le.trans h2)
  have w958299 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have w607208 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w814361 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul w607208 (w384177.trans w983297) (by positivity) E.sc.w282656.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.w487912]) (by linarith)
  linarith

theorem w028137 (E : w541013 L) (hd : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ) {r q : ℕ}
    (hq : E.P ^ r * E.Υ ^ 2 ≤ q) : Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have w747623 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hP0 : 0 < E.P := lt_of_lt_of_le (by norm_num) E.w982104
  have w895930 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hP0 r
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos w895930 (by positivity)) hq'
  have w551961 : 0 ≤ E.sc.τ := E.sc.w282656.le
  have w804048 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ w747623 (by norm_num)
  have a1 := mul_le_mul_of_nonneg_right hd w895930.le
  have a2 := mul_le_mul_of_nonneg_left hq' w551961
  rw [div_le_iff₀ w190203]
  nlinarith [mul_nonneg (mul_nonneg w551961 w895930.le) (sub_nonneg.2 w804048)]

end w920300.w541013.w807845

namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w521092 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Fintype Γ] (r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (Y : ∀ i, w131897 → w778835 E.w.D (q i)) (V : w131897 → Γ),
      w369767 (fun o => ((fun i => Y i o), V o)) → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      ∃ Ê : ι → w131897 → w778835 E.w.D (E.P ^ r), w369767 (fun o => ((fun i => Ê i o), V o)) ∧
        ∀ i, v780494 (fun o => Ê i o ≠ E.v163401 r (Y i) o) ≤ E.sc.τ / 32 := by
  refine ⟨2, fun E hE ι _ _ Γ _ r q _ Y V hU hq => ?_⟩
  have hd := w807845.w208423 E hE.1 (w807845.w362155 E hE)
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) (hq i)
  obtain ⟨Ê, w943045, w337904⟩ := w807845.w181760 (E.P ^ r) q Y V hk hU
  refine ⟨Ê, w943045, fun i => ?_⟩
  have h1 : ∀ o, E.v163401 r (Y i) o = fun j => (((Y i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (w807845.w209802 E r (Y i) o)
  simp only [h1]
  exact (w337904 i).trans (w807845.w028137 E hd (hq i))

theorem w048108 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {Γ : Type} [Fintype Γ] (r q' : ℕ) [NeZero q'] (Y : w131897 → w778835 E.w.D q') (V : w131897 → Γ),
      w369767 (fun o => (Y o, V o)) → E.P ^ r * E.Υ ^ 2 ≤ q' →
      ∃ Ê : w131897 → w778835 E.w.D (E.P ^ r), w369767 (fun o => (Ê o, V o)) ∧
        v780494 (fun o => Ê o ≠ E.v163401 r Y o) ≤ E.sc.τ / 32 := by
  obtain ⟨c, hc⟩ := w521092 (L := L)
  refine ⟨c, fun E hE Γ _ r q' _ Y V hU hq => ?_⟩
  let e : w778835 E.w.D q' × Γ ≃ (Unit → w778835 E.w.D q') × Γ :=
    { toFun := fun z => (fun _ => z.1, z.2)
      invFun := fun y => (y.1 (), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Ê, w943045, w337904⟩ := @hc E hE Unit _ _ Γ _ r (fun _ => q') (fun _ => inferInstance) (fun _ => Y) V
    (w063112.w523873 hU e) (fun _ => hq)
  let e' : (Unit → w778835 E.w.D (E.P ^ r)) × Γ ≃ w778835 E.w.D (E.P ^ r) × Γ :=
    { toFun := fun y => (y.1 (), y.2)
      invFun := fun z => (fun _ => z.1, z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨Ê (), w063112.w523873 w943045 e', w337904 ()⟩

theorem w753741 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (r q q₁ : ℕ) [NeZero q] [NeZero q₁] (X : w131897 → w778835 E.w.D q) (Y : w131897 → w778835 E.w.D q₁),
      w369767 (fun o => (X o, Y o)) → q₁ * E.Υ ≤ q →
      v780494 (fun o => E.w.w623945 1 (E.w947723 X Y) o ≠ E.w.w623945 1 X o + E.w.w623945 1 Y o) ≤ E.sc.τ / 32 ∧
        v780494 (fun o => E.v163401 r (E.w947723 X Y) o ≠ E.v163401 r X o + E.v163401 r Y o) ≤ E.sc.τ / 32 := by
  classical
  refine ⟨2, fun E hE r q q₁ _ _ X Y hU hq => ?_⟩
  have hd := w807845.w208423 E hE.1 (w807845.w362155 E hE)
  have hX : w369767 X := w063112.w812984 (E := X) (E' := Y) hU
  have w094685 : q₁ ≤ q := le_trans (Nat.le_mul_of_pos_right q₁ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) hq
  have w573381 : ∀ o, ¬ (∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) →
      ∀ j, (E.w947723 X Y o j).val = (X o j).val + (Y o j).val := by
    intro o hn j
    have h1 : (X o j).val < q - q₁ := by
      by_contra h
      exact hn ⟨j, Finset.mem_univ j, Nat.le_of_not_lt h⟩
    have h2 := ZMod.val_lt (Y o j)
    simp only [w541013.w947723]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (Y o j).val < q),
      Nat.mod_eq_of_lt (by omega)]
  have hW : v780494 (fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) ≤ E.sc.τ / 32 := by
    refine (w807845.w294598 _ _).trans ?_
    have hj : ∀ j, v780494 (fun o => q - q₁ ≤ (X o j).val) ≤ (q₁ : ℝ) / q := by
      intro j
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod q) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have w404303 : w369767 (fun o => X o j) := by
        have := w369767.comp hX (w904530 _ hs)
        convert this using 1
        funext o
        rfl
      have := w883580.w961856.w386162 w404303 (q - q₁)
      rwa [Nat.sub_sub_self w094685] at this
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w985840 : (q₁ : ℝ) * E.Υ ≤ q := by exact_mod_cast hq
    calc ∑ j ∈ (Finset.univ : Finset E.w.D), v780494 (fun o => q - q₁ ≤ (X o j).val)
        ≤ ∑ _j ∈ (Finset.univ : Finset E.w.D), (q₁ : ℝ) / q := Finset.sum_le_sum fun j _ => hj j
      _ = Fintype.card E.w.D * (q₁ : ℝ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ E.sc.τ / 32 := by
        rw [div_le_iff₀ w190203]
        have a1 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg q₁ : (0 : ℝ) ≤ q₁)
        have a2 := mul_le_mul_of_nonneg_left w985840 E.sc.w282656.le
        nlinarith
  constructor
  · refine (w883580.w961856.w283086
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    simp only [v690086.w178017.w623945, w883580.Field.w136914, w573381 o hn, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  · refine (w883580.w961856.w283086
      (B := fun o => ∃ j ∈ (Finset.univ : Finset E.w.D), q - q₁ ≤ (X o j).val) fun o ho => ?_).trans hW
    by_contra hn
    apply ho
    funext j
    simp only [Pi.add_apply, w807845.w209802, w573381 o hn j, Nat.cast_add, Int.cast_add]

end w920300.w541013

end
