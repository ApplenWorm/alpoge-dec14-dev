module

public import P.M80458
public import P.M59972
public import P.M77563

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w459836
open w357961 w357961.w080701 w903466 w883580 w883580.Field

def w005858 {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, w778835 D (q i)) × ((ι → w778835 D a) × (ι → w778835 D b))) ≃
      ((∀ i : ι, w778835 D (q i)) × ((ι → w778835 D a) × (ι → w778835 D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem w440379 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, w131897 → w778835 D (q i)) (Dg : ∀ i, w131897 → w778835 D a)
    (H : ∀ i, w131897 → w778835 D b)
    (h : w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    w369767 (v908891 (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (v908891 (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  w063112.w523873 h (w005858 q a b)

def w117678 (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem w820926 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (w117678 a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (w117678 a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [w117678, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def w143041 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (w820926 hN)

def w949901 {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, w778835 D (q i)) × ((ι → w778835 D a) × (ι → w778835 D b))) ≃
      ((ι → w778835 D N) × (∀ i : ι, w778835 D (q i))) where
  toFun z := (fun i j => w143041 hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((w143041 hN).symm (y.1 i j)).1, fun i j => ((w143041 hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def v766315 {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → w778835 D N) × (∀ i : ι, w778835 D (q i))) ≃ ((∀ i : ι, w778835 D (q i)) × (ι → w778835 D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem w059539 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : w778835 D q) (j : D) : w909024 b q (w136914 b x) j = x j := by
  rw [w883580.Field.w147857 b x]

theorem w090722 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : w778835 D n) : w154501 b (w136914 b x) ≤ n := by
  unfold w154501
  refine Finset.sup_le fun j _ => ?_
  rw [w883580.Field.w577046, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem w004731 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : w131897 → (α : σ) → w778835 D (N α)} {X' : w131897 → (α : σ) → w778835 D (q α)} (h : w369767 (v908891 Y X')) (α : σ) :
    v780494 (fun o => w136914 b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ w136914 b (Y o α) + w136914 b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨w597482, -, w649616⟩ := w250976.1 h
  have w817816 : w369767 fun o => Y o α := ((w834876 (E := fun α o => Y o α)).1 w597482).1 α
  have w418712 : w357961.w080701.Indep (fun o => Y o α) (fun o => w136914 b (X' o α)) :=
    w649616.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := w883580.Field.w155340 b w817816 w418712 (B := q α) fun o => w090722 b (X' o α)
  have e : ∀ o, w251105 b (Y o α) (w136914 b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [w251105, w909024, w883580.Field.w577046]
  simp only [e] at hw
  exact_mod_cast hw

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun o ho => h o ho)

theorem w735269 {A B : w131897 → Prop} {a c : ℝ} (ha : v780494 A ≤ a) (hc : v780494 B ≤ c) :
    v780494 (fun o => A o ∨ B o) ≤ a + c := by
  have h : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B := by
    simp only [v780494, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem w265166 {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end w920300.w541013.w459836

end
