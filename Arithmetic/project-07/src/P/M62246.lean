module

public import P.M49428
public import P.M95557

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w433123
open w919496
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)]

def w623087 (a b : ∀ i, L i) : Prop := Tendsto (fun i => v560712 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem w623087.v558824 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, v560712 (a i) (b i) ≤ f i) :
    w623087 𝒰 L a b := squeeze_zero (fun _ => w678893 ..) h hf

theorem w623087.v425499 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : w623087 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, w445792])

theorem w623087.symm {a b : ∀ i, L i} (h : w623087 𝒰 L a b) : w623087 𝒰 L b a := .v558824 h fun _ => (w640794 ..).le

theorem w623087.trans {a b c : ∀ i, L i} (h : w623087 𝒰 L a b) (h' : w623087 𝒰 L b c) : w623087 𝒰 L a c :=
  .v558824 (by simpa using Tendsto.add h h') fun i => w654087 _ (b i) _

theorem w623087.v479243 {a a' b b' : ∀ i, L i} (h : w623087 𝒰 L a a') (h' : w623087 𝒰 L b b') : w623087 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : w623087 𝒰 L (a ⊔ b) (a' ⊔ b) := .v558824 h fun _ => w886451 ..
  have h₂ : w623087 𝒰 L (b ⊔ a') (b' ⊔ a') := .v558824 h' fun _ => w886451 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem w623087.v467638 {a a' b b' : ∀ i, L i} (h : w623087 𝒰 L a a') (h' : w623087 𝒰 L b b') : w623087 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : w623087 𝒰 L (a ⊓ b) (a' ⊓ b) := .v558824 h fun _ => w899867 ..
  have h₂ : w623087 𝒰 L (b ⊓ a') (b' ⊓ a') := .v558824 h' fun _ => w899867 ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def w110465 : Setoid (∀ i, L i) := ⟨w623087 𝒰 L, fun _ => .v425499 (.of_forall fun _ => rfl), .symm, .trans⟩

def w824036 : Type u := Quotient (w110465 𝒰 L)

variable {L}

def w824036.mk (a : ∀ i, L i) : w824036 𝒰 L := Quotient.mk (w110465 𝒰 L) a

variable {𝒰}

theorem w824036.w172968 : Function.Surjective (w824036.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem w824036.w875217 {a b : ∀ i, L i} : w824036.mk 𝒰 a = w824036.mk 𝒰 b ↔ w623087 𝒰 L a b := Quotient.eq

instance : Max (w824036 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => w623087.v479243 h h'⟩
instance : Min (w824036 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => w623087.v467638 h h'⟩

theorem w824036.w319166 (a b : ∀ i, L i) : w824036.mk 𝒰 (a ⊔ b) = w824036.mk 𝒰 a ⊔ w824036.mk 𝒰 b := rfl
theorem w824036.w950845 (a b : ∀ i, L i) : w824036.mk 𝒰 (a ⊓ b) = w824036.mk 𝒰 a ⊓ w824036.mk 𝒰 b := rfl

instance : Lattice (w824036 𝒰 L) :=
  Lattice.mk'
    (w824036.w172968.forall₂.2 fun a b => congrArg (w824036.mk 𝒰) (sup_comm a b))
    (w824036.w172968.forall₃.2 fun a b c => congrArg (w824036.mk 𝒰) (sup_assoc a b c))
    (w824036.w172968.forall₂.2 fun a b => congrArg (w824036.mk 𝒰) (inf_comm a b))
    (w824036.w172968.forall₃.2 fun a b c => congrArg (w824036.mk 𝒰) (inf_assoc a b c))
    (w824036.w172968.forall₂.2 fun _ _ => congrArg (w824036.mk 𝒰) sup_inf_self)
    (w824036.w172968.forall₂.2 fun _ _ => congrArg (w824036.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def w824036.v500975 : LatticeHom (∀ i, L i) (w824036 𝒰 L) := ⟨⟨w824036.mk 𝒰, w824036.w319166⟩, w824036.w950845⟩

theorem w824036.w500972 : Monotone (w824036.mk 𝒰 (L := L)) := OrderHomClass.mono (w824036.v500975 𝒰 L)

theorem w824036.w760578 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    w824036.mk 𝒰 a ≤ w824036.mk 𝒰 b :=
  sup_eq_right.1 (w824036.w875217.2 (.v425499 (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (w824036 𝒰 L) where
  top := w824036.mk 𝒰 ⊤
  le_top := w824036.w172968.forall.2 fun _ => w824036.w500972 le_top
  bot := w824036.mk 𝒰 ⊥
  bot_le := w824036.w172968.forall.2 fun _ => w824036.w500972 bot_le

theorem w836559 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := w849696 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (w694147.w377091 mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (w472769 (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem w246584 {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := w849696 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (w694147.w213685 anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (w472769 (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem w824036.w775230 {A : ℕ → w824036 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, w824036.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => w824036.w172968 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, w824036.w319166, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem w824036.w876542 {A : ℕ → w824036 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, w824036.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => w824036.w172968 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [w824036.w950845, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), v296260 (L i) ≤ C)
include hC

theorem w114475 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (w973788 𝒰 fun i => val (a i))) :=
  w329950 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (w694147.w919790 _)).trans_le ((w694147.w021539 _).trans hi))

theorem w623087.w364654 {a b : ∀ i, L i} (h : w623087 𝒰 L a b) :
    (w973788 𝒰 fun i => val (a i)) = w973788 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((w114475 hC a).sub (w114475 hC b)).abs h fun _ => w318761 ..

def w824036.val : w824036 𝒰 L → ℝ := Quotient.lift (fun a => w973788 𝒰 fun i => w357961.val (a i)) fun _ _ h => w623087.w364654 hC h

theorem w824036.w466224 (a : ∀ i, L i) : Tendsto (fun i => w357961.val (a i)) 𝒰 (𝓝 (w824036.val hC (w824036.mk 𝒰 a))) :=
  w114475 hC a

theorem w824036.w391512 (A B : w824036 𝒰 L) : w824036.val hC (A ⊔ B) + w824036.val hC (A ⊓ B) = w824036.val hC A + w824036.val hC B := by
  obtain ⟨a, rfl⟩ := w824036.w172968 A
  obtain ⟨b, rfl⟩ := w824036.w172968 B
  exact tendsto_nhds_unique ((w824036.w466224 hC (a ⊔ b)).add (w824036.w466224 hC (a ⊓ b)))
    (((w824036.w466224 hC a).add (w824036.w466224 hC b)).congr fun i => (w919496.w391512 (a i) (b i)).symm)

theorem w824036.strict : StrictMono (w824036.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := w824036.w172968 A
  obtain ⟨b, rfl⟩ := w824036.w172968 B
  have hb : w824036.mk 𝒰 (a ⊔ b) = w824036.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => v560712 (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (w824036.val hC (w824036.mk 𝒰 (a ⊔ b)) - w824036.val hC (w824036.mk 𝒰 a))) :=
    ((w824036.w466224 hC (a ⊔ b)).sub (w824036.w466224 hC a)).congr fun i => (w217093 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => w678893 ..).lt_of_ne fun h => hAB.ne (w824036.w875217.2 ?_))
  rwa [← h] at hd

theorem w824036.up (A : ℕ → w824036 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => w824036.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => w824036.val hC (A n)) atTop (𝓝 (w824036.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := w824036.w775230 hA
  obtain rfl : A = fun n => w824036.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, w573381⟩ := w836559 ha (fun n => w824036.w466224 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, w824036.mk 𝒰 (a n) ≤ w824036.mk 𝒰 b := fun n => w824036.w760578 (hab n)
  refine ⟨w824036.mk 𝒰 b, hle, ?_⟩
  suffices h : w824036.val hC (w824036.mk 𝒰 b) = ⨆ n, w824036.val hC (w824036.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((w824036.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (w824036.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (w824036.w466224 hC b) (w573381 k)).trans (add_le_add_right hk.le _)

theorem w824036.v105279 (A : ℕ → w824036 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => w824036.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => w824036.val hC (A n)) atTop (𝓝 (w824036.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := w824036.w876542 hA
  obtain rfl : A = fun n => w824036.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, w573381⟩ := w246584 ha (fun n => w824036.w466224 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, w824036.mk 𝒰 b ≤ w824036.mk 𝒰 (a n) := fun n => w824036.w760578 (hab n)
  refine ⟨w824036.mk 𝒰 b, hle, ?_⟩
  suffices h : w824036.val hC (w824036.mk 𝒰 b) = ⨅ n, w824036.val hC (w824036.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((w824036.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (w824036.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (w824036.w466224 hC b) (w573381 k))

@[reducible] def w824036.w717968 : w919496 (w824036 𝒰 L) where
  val := w824036.val hC
  w391512 := w824036.w391512 hC
  strict := w824036.strict hC
  up := w824036.up hC
  down := w824036.v105279 hC

theorem w824036.v584202 : w824036.val hC ⊥ = 0 :=
  w364654 (tendsto_const_nhds.congr fun _ => w694147.val_bot.symm)

@[reducible] def w824036.w278972 : w694147 (w824036 𝒰 L) := @w694147.w263992 _ _ _ (w824036.w717968 hC) (w824036.v584202 hC)

end w357961.w433123
