module

public import P.M95204

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → v297605) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem w569882 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem w029191 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    w692556 S q (fun _ a => Quotient.mk σ a.out) (w536946 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [w692556, w536946]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => w229764 ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, w569882 (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, w569882 (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem w101017 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = w907786 y S := by
  haveI := hS.to_subtype
  exact (G.w385255 _).trans (w604035 y S)

omit [Fintype Ω] [Fintype P] in
private theorem w463490 {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    w860049 κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [w515047 κ σ hN]; exact inf_le_right
  · rw [w061417 κ σ hN]; exact h hN

private theorem w641986 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    w255801 G w y (w860049 κ {q} σ) ≤ w255801 G w y κ + (w907786 y (insert q S) - w907786 y S) * v923614 σ := by
  classical
  have key := v412880.w542858 G.tov412880 (w536946 w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v w573381 => by
      obtain ⟨x₀, hx₀⟩ := w585215 hx
      simp only [hx₀, w569882 (h u hu), w569882 (h v w573381)]) q
  rw [w101017 G y (insert_nonempty q S), w101017 G y hS, Fintype.card_eq_nat_card] at key
  refine (G.v163401 (v949032.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (w029191 w hS h q _).symm
  refine sum_congr rfl fun x _ => w229764 (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [w515047 κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [w061417 κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem w561069 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    w255801 G w y (w860049 κ N σ) ≤ w255801 G w y κ + (w907786 y (N ∪ S) - w907786 y S) * v923614 σ := by
  induction N using Finset.induction_on with
  | empty => simp [w293096]
  | insert q N hq ih =>
    have step := w641986 G w y (κ := w860049 κ N σ) (hS.mono subset_union_right)
      (fun u hu => w463490 fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← w708058, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def w285412 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def v746880 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem w169290 : w285412 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem w285412.w860049 (h : ∀ p, w285412 Γ (κ p)) (hσ : w285412 Γ σ) (N : Finset P) (p : P) :
    w285412 Γ (w860049 κ N σ p) := by
  unfold v921000.w860049
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem v746880.mono {s s' : Setoid Ω} (h : v746880 Γ s) (hs : s ≤ s') : v746880 Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

@[reducible] def w285412.v492508 {s : Setoid Ω} (h : w285412 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def w285412.v639631 {s : Setoid Ω} (h : w285412 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.v492508
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem w285412.v158400 {s : Setoid Ω} (h : w285412 Γ s) (g : Γ) (x : Ω) :
    h.v639631 g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem w638304 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, w285412 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : w285412 Γ σ)
    (hσ' : v746880 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    w255801 G w y κ + (w907786 y (insert q S) - w907786 y S) * v923614 σ ≤ w255801 G w y (w860049 κ {q} σ) := by
  classical
  letI := hσ.v492508
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := w583283 G (fun p => (hκ p).v639631) (w536946 w fun p => Quotient.mk (κ p))
    (w039969 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold w536946
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← w285412.v158400 (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact w229764 Iff.rfl) S (fun v w573381 x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v w573381) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (w569882 h (g • b)).trans (congrArg (g • ·) (w569882 h b)).symm) y q
  rw [w604035, w604035, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.v163401 (w173961 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (w029191 w (singleton_nonempty u)
      (fun v w573381 => by rw [mem_singleton.1 w573381]; exact h) q z).trans
        (sum_congr rfl fun _ _ => w229764 Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (w944201 κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [w515047 κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem w600275 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, w285412 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : w285412 Γ σ)
    (hσ' : v746880 Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    w255801 G w y κ + (w907786 y (N ∪ S) - w907786 y S) * v923614 σ ≤ w255801 G w y (w860049 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [w293096]
  | insert q N hq ih =>
    have step := w638304 G y hw h0 (w285412.w860049 hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => w944201 κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [w061417 κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (w463490 fun _ => h) q
    rw [← w708058, ← insert_union] at step
    linarith

end w357961.v174784.v921000
