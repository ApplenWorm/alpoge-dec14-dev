import P.M72830
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra w687479 Ω] {ξ η : Fin N → Ω} {P P' : w287700 N} {k k' : ℕ} {S : Set (w260135 N)}
def w380327 (ξ η : Fin N → Ω) (k : ℕ) (P : w287700 N) : Prop := ∃ q : w260135 N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem w380327.mono (h : w380327 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : w380327 ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem w380327.v873474 (h : w380327 ξ η k P) (h' : w380327 ξ η k' P') : w380327 ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem w804516 (x y : Fin N → Ω) (q : w260135 N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem w768239 {Ω' : Type} [Field Ω'] [Algebra w687479 Ω'] {a b : Fin N → Ω'}
    (h : w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b)) : w001567 w687479 (Sum.elim η ξ) ≤ w001567 w687479 (Sum.elim b a) :=
  fun q hq => (w804516 a b q).symm.trans (h ((w804516 ξ η q).trans hq))
theorem w380327.swap (h : w380327 ξ η k P) : w380327 η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (w804516 _ _ q).trans_ne b,
    fun x y i n => c y x (w768239 i) ((w804516 x y q).symm.trans_ne n)⟩
theorem w582796.swap (h : w582796 ξ η k P) : w582796 η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((w804516 _ _ q).trans_ne n)
  ⟨b, a, p, w768239 i, (w804516 a b q).symm.trans_ne r⟩
theorem w479349 {B : w047994 N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : w380327 ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (w804516 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ w096719 l Sum.swap)
    rwa [v857391, Sum.swap_rightInverse.surjective.range_comp z, v857391, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem w072722 (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem v153280 (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem w035300.w109963 (h : w035300 S N) (i : v658437 ξ) (o : w662836 S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((w611526.1 i).trans (w608003 ((w072722 ξ η).trans (w509514 _))))
theorem w035300.eq [IsAlgClosed Ω] (h : w035300 S N) (i : v658437 ξ) (j : v658437 η) (o : w662836 S (Sum.elim ξ η)) :
    v510590 (range η) = v510590 (range ξ) :=
  (w346901 ((v153280 ξ η).trans (w330118 i (w072722 ξ η) (h Ω ξ η i o)))).antisymm
    (w346901 ((w072722 ξ η).trans (w330118 j (v153280 ξ η) (h Ω ξ η i o))))
def v780494 (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem w939392 (z : Fin 4 × Fin N → Ω) (i j) (q : w260135 N) :
    aeval z (rename (v780494 i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, v780494, Sum.comp_elim]
def w005260 (S : Set (w260135 N)) : Set (MvPolynomial (Fin 4 × Fin N) w687479) :=
  rename (v780494 0 1) '' S ∪ (rename (v780494 2 1) '' S ∪ rename (v780494 2 3) '' S)
theorem w778274 {z : Fin 4 × Fin N → Ω} : w662836 (w005260 S) z ↔ w662836 S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    w662836 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ w662836 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [w662836, w005260, mem_union, or_imp, forall_and, forall_mem_image, w939392]
theorem w219026 {T : ℕ} (d : w943908 S T) : w943908 (w005260 S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem w069020 [IsAlgClosed Ω] (h : w035300 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, v658437 (z ∘ Prod.mk s)) (o : w662836 (w005260 S) z) (t : Fin 4) :
    range z ⊆ v510590 (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := w778274.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, v510590 (range (z ∘ Prod.mk s)) = v510590 (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact w509514 _ ⟨l, rfl⟩
theorem w919165 (h : w035300 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, v658437 (z ∘ Prod.mk s)) (o : w662836 (w005260 S) z) : Top (w005260 S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (w608003 (w069020 h (fun s => w099436 l _ (i s)) o' 0)).trans ((w072893 _).trans
    ((by simpa using w611526.1 (i 0) : _ ≤ v857391 w687479 (z ∘ Prod.mk 0)).trans
      (w608003 ((range_comp_subset_range _ _).trans (w509514 _)))))⟩
def w574720 (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem w456381 {x y x' y' : Fin N → Ω} (a : v658437 x) (b : v658437 y) (c : v658437 x') (d : v658437 y') (s) : v658437 (w574720 x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem w250842 {ι : Type} {z : ι → Ω} (h : v658437 z) (a : ι → w687479) : w001567 w687479 z ≤ w001567 w687479 a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem w550146 {ι : Type} {z : ι → Ω} {q : MvPolynomial ι w687479} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem v899362 (int : w397049) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → w687479) → Prop) (P₁ P₂ P₃ : w287700 N), 2 ≤ T → w943908 S T → K + K + K + k ≤ T → w035300 S N →
    v658437 x → v658437 y → v658437 x' → v658437 y' → w662836 S (Sum.elim x y) → w662836 S (Sum.elim x' y) → w662836 S (Sum.elim x' y') → w380327 x y K P₁ →
    w380327 x' y K P₂ → w380327 x' y' K P₃ → (∀ ρ : w047994 N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      w582796 x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l w573381 w674330 w399631 w514551 w532452 w802905 w538570 w179563 ⟨q₁, a1, w747348, c1⟩ ⟨q₂, a2, w583709, c2⟩
      ⟨q₃, a3, w462446, w915672⟩ gen q w560602 w810668 => by
  have o : w662836 (w005260 S) (w574720 x y x' y') := w778274.2 ⟨w802905, w538570, w179563⟩
  have i := w456381 w674330 w399631 w514551 w532452
  have w627172 := fun s t (q : w260135 N) => totalDegree_rename_le (v780494 s t) q
  obtain ⟨ρ, r1, r2, w080042⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (v780494 0 1) q₁ * rename (v780494 2 1) q₂ * rename (v780494 2 3) q₃ * rename (v780494 0 3) q) h (w219026 d) (w919165 w573381 i o) (w069020 w573381 i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((w627172 _ _ _).trans a1) ((w627172 _ _ _).trans a2))) ((w627172 _ _ _).trans a3))) ((w627172 _ _ _).trans w560602))).trans l)
    (by simp only [map_mul, w939392]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero w747348 w583709) w462446) w810668)
  obtain ⟨a, ha, n⟩ := gen ρ (w550146 r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := w389911 (w250842 w674330 a)
  obtain ⟨w617143, w020316⟩ := w080042 O r P m n
  change aeval _ _ ≠ 0 at w020316
  simp only [map_mul, w939392, mul_ne_zero_iff] at w020316
  have j := fun s t => P.w178353 (ξ := w574720 x y x' y' ∘ Prod.mk s) (η := w574720 x y x' y' ∘ Prod.mk t) (fun _ => w617143 _) fun _ => w617143 _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) w020316.1.1.1, c2 _ _ (j 2 1) w020316.1.1.2, w915672 _ _ (j 2 3) w020316.1.2⟩, j 0 3, w020316.2⟩
theorem w600242 (w750059 : w933428) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (w260135 N)) (f f' : ℕ → E291425.v838904 w687479 N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω), w224615 f L W U → w224615 f' L W U → (v858917 f' 0 i).d = (v858917 f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → w943908 S (W ^ ρ) → Top S (Sum.elim ξ η) → v658437 ξ → range η ⊆ v510590 (range ξ) →
    w582796 ξ η (W ^ (2 * i * c)) (fun a b => v364617 f 0 i a ∧ v364617 f' 0 i b ∧ v679732 (w059429 f 0 a i) ≤ U ∧ ∀ l, v154339 (w059429 f' 0 b i l) ≤ h₀) →
      w380327 ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => v364617 f 0 i a ∧ v364617 f' 0 i b ∧
        ∀ l, v154339 (w059429 f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + v679732 (w059429 f 0 a i)) :=
  (w750059 N).imp fun c w750059 S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := w943659 h (s.w624794 l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.v014755 fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((w479349 (w864893.1 o) (s.w968514 l')).swap.v873474 (w479349 (w864893.1 o') (s'.w968514 l'))).v873474
    (w750059 S _ _ Ω ξ η (W ^ ρ) U h₀ (w616653 h r1) ((w943659 h le_rfl r2).trans (s.w624794 l').1) e s.one h0 d t i'
      (fun l => w571802.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.v401834 l' p.1, s'.v401834 l' p.2.1, by
        rw [p.1.v858917.2, p.2.1.v858917.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (w571527 h (w571527 h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := w864893.2 p
  have p' := w864893.2 p'
  have := q (s.v401834 l' p) (s'.v401834 l' p')
  rw [p.v858917.2, p'.v858917.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def w283858 (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem w283858.up {n : ℕ} : ∀ {a b}, w283858 T n a b → w283858 T (n + 1) a b ∧ ∀ c, T b c → w283858 T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem v142819 {a : α} {n : ℕ} (h : {c | w283858 T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → w283858 T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | w283858 T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, w283858 T (m + 1) a c ∧ ¬ w283858 T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (w283858.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end w901613.K
