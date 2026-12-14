module

public import P.M19127
public import P.M50951
import P.M49463
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K}
def v825352 (f : M.tov747052.w775052) : M.Sub Unit := v747052.Sub.v945542 f ⊤
def Stab (f : M.tov747052.w775052) (S : M.Sub Unit) : Prop := S.v945542 f ≤ S
theorem w221558 (u : M.tov747052.w775052ˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    w322504.w553964 (M := M) (S.v945542 u.1) = w322504.w553964 S := by
  obtain ⟨φ, hφ, happ⟩ := w322504.w353791 u; rw [← happ]; exact hφ ι S
theorem w547876 (u : M.tov747052.w775052ˣ) : ∃ φ : M.tov747052.Hom M.tov747052,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.v945542 u.1 := by
  obtain ⟨φ, -, happ⟩ := w322504.w353791 u; exact ⟨φ, fun ι _ S => happ ι S⟩
def w960654 (u : M.tov747052.w775052ˣ) : M.tov747052.Hom M.tov747052 := (w547876 u).choose
theorem w158848 (u : M.tov747052.w775052ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (w960654 u).app ι S =
    S.v945542 u.1 := (w547876 u).choose_spec ι S
theorem w577193 (u : M.tov747052.w775052ˣ) (S : M.Sub Unit) : w322504.w553964 (M := M) ((w960654 u).app Unit S)
    = w322504.w553964 S := by
  rw [w158848]; exact w221558 u S
def w610807 (u : M.tov747052.w775052ˣ) (x : M.F) : M.F := w322504.w842033 (w960654 u) (w577193 u) x
theorem w440119 (u : M.tov747052.w775052ˣ) (x : M.F) (a : ℝ) : (w610807 u x).step a = (x.step a).v945542
    u.1 := w158848 u Unit (x.step a)
theorem w543881 (u u' : M.tov747052.w775052ˣ) (x : M.F) : w610807 (u * u') x = w610807 u (w610807 u' x) := by
  refine w560912.ext (funext fun a => ?_)
  rw [w440119, w440119, w440119, Units.val_mul, v747052.Sub.w135733]
theorem w836857 (u : M.tov747052.w775052ˣ) (x y : M.F) : w610807 u (x ⊞₂ y) = w610807 u x ⊞₂ w610807 u y :=
  w322504.w127528 _ _ x y
theorem w777593 (u : M.tov747052.w775052ˣ) (c : ℝ≥0) (x : M.F) : w610807 u (c • x) = c • w610807 u x :=
  w322504.w919229 _ _ c x
theorem w767119 (u : M.tov747052.w775052ˣ) (x y : M.F) : w530770 (w610807 u x) (w610807 u y) = w530770 x y :=
  w723331 (w322504.w483992 _ _) (w322504.w608777 _ _) x y
theorem w551076 {u : M.tov747052.w775052ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : w610807 u x = x := by
  refine w560912.ext (funext fun a => ?_); rw [w440119]
  exact w322504.w481802 (h a) (w221558 u _).ge
section Calculus
variable {e f g : M.tov747052.w775052} {S : M.Sub Unit}
theorem w613999 (f g : M.tov747052.w775052) : v825352 (f * g) = (v825352 g).v945542 f := v747052.Sub.w135733 f g ⊤
theorem w675749 (f g : M.tov747052.w775052) : v825352 (f * g) ≤ v825352 f := v747052.Sub.w571547 f g
theorem w278915 (f g : M.tov747052.w775052) : v825352 (f + g) ≤ v825352 f ⊔ v825352 g := v747052.Sub.w588601 f g ⊤
theorem w305339 : v825352 f = ⊥ ↔ f = 0 := v747052.Sub.w924329
theorem w210015 (he : e * e = e) : v825352 f ≤ v825352 e ↔ e * f = f := v747052.Sub.w827412 he
theorem w291878 (f : M.tov747052.w775052) (S : M.Sub Unit) : S.v945542 f ≤ v825352 f :=
  v747052.Sub.w316784 f le_top
theorem w832570 (f : M.tov747052.w775052) : w322504.w553964 (v825352 f) = w322504.v857391 f := rfl
theorem Stab.v665726 (S : M.Sub Unit) : Stab 0 S := (v747052.Sub.w661116 S).trans_le bot_le
theorem Stab.v122109 (S : M.Sub Unit) : Stab 1 S := (v747052.Sub.w830938 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (v747052.Sub.w135733 f g S).trans_le ((v747052.Sub.w316784 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (v747052.Sub.w588601 f g S).trans (sup_le hf hg)
theorem Stab.v121055 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (v747052.Sub.w712659 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (v747052.Sub.w245241 c f S).trans hf
theorem Stab.v078602 {J : Type*} {s : Finset J} {a : J → M.tov747052.w775052} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := v747052.Sub.w962122 h
theorem w521557 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, w322504.v857391 f ≤ r n) : f = 0 :=
  w322504.w794152.1 (le_antisymm (ge_of_tendsto hr h) (w322504.w445682 f))
end Calculus
structure w067741 (M : w322504.{0} K) where
  π : ℤ → M.tov747052.w775052
  idem : ∀ i, π i * π i = π i
  w775305 : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, v825352 (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * w322504.w553964 (v825352 (π i))
namespace w067741
variable (G : w067741 M)
def v494659 (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, v825352 (G.π l)
def v269580 (i : ℤ) : M.Sub Unit := ⨆ l < i, v825352 (G.π l)
def w083006 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem w425475 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  · subst h; exact G.idem i
  · exact G.w775305 i j h
theorem w087908 (a : ℤ → M.tov747052.w775052) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.w775305 j i hj, mul_zero]
theorem w251827 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.w087908 (fun _ => 1) hi
theorem w615180 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.w251827 (h hi)
private theorem w978117 (s : Finset ℤ) :
    w322504.v857391 (∑ i ∈ s, G.π i) = ∑ i ∈ s, w322504.w553964 (v825352 (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [w322504.w794152]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine w322504.w672522 (G.idem a) (G.w615180 subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.w775305 a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.w775305 j a (by rintro rfl; exact ha hj)
theorem w626800 : Summable fun i : ℤ => w322504.w553964 (v825352 (G.π i)) := by
  refine summable_of_sum_le (c := M.v296260) (fun _ => w322504.w847496 _) fun s => ?_; rw [← G.w978117]
  exact w322504.w168669 le_top
theorem w912097 : Tendsto (fun s : Finset ℤ => w322504.v857391 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.v296260 ≤ ∑' i, w322504.w553964 (v825352 (G.π i)) := by
    have := w694147.w123700 (L := M.Sub Unit) (a := fun i => v825352 (G.π i)) G.w626800
    rwa [G.total] at this
  have hle : ∑' i, w322504.w553964 (v825352 (G.π i)) ≤ M.v296260 :=
    G.w626800.tsum_le_of_sum_le fun s => by rw [← G.w978117]; exact w322504.w168669 le_top
  have key : ∀ s : Finset ℤ,
      w322504.v857391 (1 - ∑ i ∈ s, G.π i) = M.v296260 - ∑ i ∈ s, w322504.w553964 (v825352 (G.π i)) := fun s => by
    have h := w322504.w472516
      (v747052.Sub.w551292 (ι := Unit) (G.w615180 (subset_refl s)))
    rw [← G.w978117]; simp only [w322504.v857391]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.v296260)).sub G.w626800.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem w067739 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * w322504.w553964 (v825352 (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (w322504.w847496 _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.w626800.mul_left (2 * t ^ 2)))
  have := w322504.w847496 (v825352 (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem w357731 (f : M.tov747052.w775052) : v825352 f = ⨆ i, v825352 (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => w675749 f _)
  refine w322504.w372272 (l := atTop)
    (T := fun s : Finset ℤ => v825352 (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => w322504.w847496 _) (fun s => (w322504.w606456 _ _).2)
      G.w912097
  · calc v825352 f = v825352 (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ v825352 (∑ i ∈ s, f * G.π i) ⊔ v825352 (f * (1 - ∑ i ∈ s, G.π i)) := w278915 _ _
      _ ≤ (⨆ i, v825352 (f * G.π i)) ⊔ v825352 (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (v747052.Sub.w962122 fun i _ => le_iSup (fun i => v825352 (f * G.π i)) i) _
theorem w061948 {f g : M.tov747052.w775052} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine w521557 G.w912097 (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (w322504.w606456 _ _).2
theorem w068013 {f g : M.tov747052.w775052} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine w521557 G.w912097 (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (w322504.w606456 _ _).1
theorem v378646 (a : ℤ → M.tov747052.w775052) : ∃ u : M.tov747052.w775052, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := w322504.w509447 (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => w322504.w445682 _) (fun i => (w322504.w606456 _ _).2)
        G.w626800)
  refine ⟨u, fun i => sub_eq_zero.1 (w521557 hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.w087908 a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, w322504.w561639]; exact (w322504.w606456 _ _).1
def v688623 (f : ℤ → K) : M.tov747052.w775052 := (G.v378646 fun i => f i • 1).choose
theorem w984951 (f : ℤ → K) (i : ℤ) : G.v688623 f * G.π i = f i • G.π i := by
  have := (G.v378646 fun i => f i • (1 : M.tov747052.w775052)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem w459284 (f : ℤ → K) (i : ℤ) : G.π i * G.v688623 f = f i • G.π i := by
  refine G.w061948 fun j => ?_
  rw [mul_assoc, G.w984951, mul_smul_comm, smul_mul_assoc, G.w425475]; split_ifs with h
  · rw [h]
  · simp
theorem w105532 (f g : ℤ → K) : G.v688623 (f * g) = G.v688623 f * G.v688623 g := by
  refine G.w061948 fun i => ?_
  rw [G.w984951, mul_assoc, G.w984951, mul_smul_comm, G.w984951, smul_smul, Pi.mul_apply,
      mul_comm]
theorem w249843 (f g : ℤ → K) : G.v688623 (f + g) = G.v688623 f + G.v688623 g := by
  refine G.w061948 fun i => ?_
  rw [G.w984951, add_mul, G.w984951, G.w984951, Pi.add_apply, add_smul]
theorem w817256 (c : K) (f : ℤ → K) : G.v688623 (c • f) = c • G.v688623 f := by
  refine G.w061948 fun i => ?_
  rw [G.w984951, smul_mul_assoc, G.w984951, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem w181547 : G.v688623 1 = 1 := by
  refine G.w061948 fun i => ?_; rw [G.w984951, one_mul, Pi.one_apply, one_smul]
theorem w768415 {f : M.tov747052.w775052} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine w322504.w372272 (l := atTop)
    (T := fun s : Finset ℤ => v825352 (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => w322504.w847496 _) (fun s => ?_)
      (by simpa using G.w912097.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change w322504.v857391 _ ≤ _; rw [this]
    linarith [w322504.w776086 ((1 - e) * f) (e * f * (1 - e)), (w322504.w606456 (1 - e) f).1,
      (w322504.w606456 (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.v078602 fun i _ => Stab.v078602 fun j _ => h _ _
    calc S.v945542 f = S.v945542 (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.v945542 (e * f * e) ⊔ S.v945542 (f - e * f * e) := v747052.Sub.w588601 _ _ _
      _ ≤ S ⊔ v825352 (f - e * f * e) := sup_le_sup hS (w291878 _ _)
theorem w505550 {f : M.tov747052.w775052} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (w606335 : ∀ i, Stab (G.π i) S) : Stab f S := G.w768415 h
theorem w522434 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.v688623 f) S := by
  refine G.w768415 fun i j => ?_; rw [G.w459284, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def v780494 (s : Set ℤ) : M.tov747052.w775052 := G.v688623 (s.indicator 1)
open Classical in
theorem w936783 (s : Set ℤ) (i : ℤ) : G.v780494 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [v780494, G.w984951]; by_cases h : i ∈ s <;> simp [h]
theorem w051792 (s t : Set ℤ) : G.v780494 s * G.v780494 t = G.v780494 (s ∩ t) := by
  rw [v780494, v780494, v780494, ← G.w105532, Set.inter_indicator_one]
theorem w020030 (s : Set ℤ) : G.v780494 s * G.v780494 s = G.v780494 s := by rw [w051792, Set.inter_self]
theorem w622687 (s : Set ℤ) : 1 -                  G.v780494 s = G.v780494 sᶜ := by
  refine G.w061948 fun i => ?_; rw [sub_mul, one_mul, G.w936783,             G.w936783]
  by_cases h : i ∈ s <;> simp [h]
theorem w861796 (i : ℤ) : G.v780494 {i} =                G.π i := by
  refine G.w061948 fun j => ?_; rw [G.w936783, G.w425475];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem w537022 (i : ℤ) : G.v780494 (Set.Ici i) - G.v780494 (Set.Ici (i + 1)) = G.π i := by
  refine G.w061948 fun j => ?_; rw [sub_mul, G.w936783, G.w936783, G.w425475]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem w554909 (f : M.tov747052.w775052) (s : Set ℤ) : (v825352 (G.v780494 s)).v945542 f = ⨆ l ∈ s, v825352 (f *
    G.π l) := by
  rw [← w613999, G.w357731]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.w936783]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact w305339.2 rfl
theorem w983829 (s : Set ℤ) : v825352 (G.v780494 s) = ⨆ l ∈ s, v825352 (G.π l) := by
  simpa [v747052.Sub.w830938] using G.w554909 1 s
theorem w390620 (i : ℤ) : G.v494659 i = v825352 (G.v780494 (Set.Ici i)) := (G.w983829 _).symm
theorem v255247 (i : ℤ) : G.v269580 i = v825352 (G.v780494 (Set.Iio i)) := (G.w983829 _).symm
theorem w474072 : Antitone G.v494659 := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem v512986 : Monotone G.v269580 :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem w773080 {i l : ℤ} (h : i ≤ l) : v825352 (G.π l) ≤ G.v494659 i := le_iSup₂_of_le l h le_rfl
theorem w746417 {i l : ℤ} (h : l < i) : v825352 (G.π l) ≤ G.v269580 i := le_iSup₂_of_le l h le_rfl
theorem v538817 (i : ℤ) : IsCompl (G.v494659 i) (G.v269580 i) := by
  rw [G.w390620, G.v255247, ← Set.compl_Ici, ← G.w622687]; exact v747052.Sub.w551292 (G.w020030 _)
theorem w388229 (f : M.tov747052.w775052) (i : ℤ) : (G.v494659 i).v945542 f = ⨆ l ≥ i, v825352 (f * G.π l) := by
  rw [G.w390620]; exact G.w554909 f _
theorem w774933 (f : M.tov747052.w775052) (i : ℤ) : (G.v269580 i).v945542 f = ⨆ l < i, v825352 (f * G.π l) := by
  rw [G.v255247]; exact G.w554909 f _
theorem w486888 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.v494659 i ⊔ S ⊓ G.v269580 i
    := by
  have key : ∀ i, Stab (G.v780494 (Set.Ici i)) S ↔ S = S ⊓ G.v494659 i ⊔ S ⊓ G.v269580 i := fun i => by
    rw [G.w390620, G.v255247, ← Set.compl_Ici, ← G.w622687]; exact v747052.w388351 (G.w020030 _) S
  simp only [← key]
  exact ⟨fun h i => G.w522434 h _, fun h i => G.w537022 i ▸ (h i).v121055 (h (i + 1))⟩
def v952861 : w067741 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  w775305 i j h := G.w775305 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.w067739 1).comp_injective inj
theorem w367837 (i : ℤ) : G.v952861.v494659 i = G.v269580 (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.w746417 (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show v825352 (G.π l) ≤ v825352 (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem w545487 (s : Set ℤ) : w322504.w553964 (v825352 (G.v780494 s)) ≤ ∑' l, s.indicator (fun l => w322504.w553964 (v825352
    (G.π l))) l := by
  have ha : ∀ l, w322504.w553964 (⨆ (_ : l ∈ s), v825352 (G.π l)) = s.indicator (fun l => w322504.w553964 (v825352 (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, w322504.w629957]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => w322504.w553964 (⨆ (_ : l ∈ s), v825352 (G.π l)) :=
    (G.w626800.indicator s).congr fun l => (ha l).symm
  rw [G.w983829, ← tsum_congr ha]
  exact w694147.w123700 (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), v825352 (G.π l)) hs
theorem w765423 : Tendsto (fun n : ℕ => (n : ℝ) * w322504.w553964 (G.v494659 n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * w322504.w553964 (v825352 (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (w322504.w847496 _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (w322504.w847496 _)) (fun n => ?_) tail
  rw [G.w390620]; refine (mul_le_mul_of_nonneg_left (G.w545487 _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.w626800.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (w322504.w847496 _)
  · simp [h]
theorem w660976 : ⨆ i, G.v494659 i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.w773080 le_rfl).trans (le_iSup G.v494659 i)))
theorem w914411 : ⨅ i, G.v494659 i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => w322504.w553964 (G.v494659 n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => w322504.w847496 _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (w322504.w847496 _) (by exact_mod_cast hn)) G.w765423
  have h0 : w322504.w553964 (⨅ i, G.v494659 i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => w322504.w168669 (iInf_le _ _))
  exact (w322504.w481802 bot_le (h0.trans w322504.w629957.ge)).symm
private theorem w910207 : IntegrableOn (fun a : ℝ => a * w322504.w553964 (G.v494659 ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => w322504.w553964 (G.v494659 ⌈a - 1 / 2⌉) := fun a b h =>
    w322504.w168669 (G.w474072 (Int.ceil_mono (by linarith)))
  refine w581649 (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => w322504.w847496 (v825352
      (G.π l)))
    (G.w067739 (1 / 2)) anti (fun _ => w322504.w847496 _) fun a _ => ?_
  rw [G.w390620]; refine (ENNReal.ofReal_le_ofReal (G.w545487 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => w322504.w847496 _) _)
    (G.w626800.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem w047005 : w023178 fun a : ℝ => G.v494659 ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.v494659 ⌈a - 1 / 2⌉ := fun a b h =>
    G.w474072 (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.w910207, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.w474072 (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.w660976.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.w914411.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * w322504.w553964 (G.v952861.v494659 ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * w322504.w553964 (G.v952861.v494659 ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.v952861.w910207)
    have w267311 : Antitone fun a : ℝ => val (G.v494659 ⌈a - 1 / 2⌉) := fun a b h => w322504.w168669 (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub w267311.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := w322504.w472516 (G.v538817 ⌈a - 1 / 2⌉)
    have hle : w322504.w553964 (G.v269580 ⌈a - 1 / 2⌉) ≤ w322504.w553964 (G.v952861.v494659 ⌈-a - 1 / 2⌉) := by
      rw [w367837]; refine w322504.w168669 (G.v512986 ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [w322504.w948958, w322504.w230914, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show w322504.w553964 _ ≤ M.v296260 from w322504.w168669 le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem w316692 : w023178 fun a : ℝ => G.v269580 (-⌈a - 1 / 2⌉) := by
  simpa only [w367837] using G.v952861.w047005
def v204373 : M.F := G.w047005.w392085
def w' : M.F := G.w316692.w392085
theorem w453511 (a : ℝ) : G.v204373.step a = G.v494659 ⌈a - 1 / 2⌉ := rfl
theorem w290717 (a : ℝ) : G.w'.step a = G.v269580 (-⌈a - 1 / 2⌉) := rfl
theorem w431398 : w560912.w880964 G.v204373 G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine w560912.w750518 dense fun a ha => ?_
  have w713276 : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => w713276 ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [w453511, w290717, key, neg_neg]; exact G.v538817 _
theorem w023243 (S : M.Sub Unit) : w560912.w911999 G.v204373 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [w486888]; constructor
  · intro h i; have hs := G.w431398.w516254 h ((i : ℝ) + 1 / 2)
    rw [w453511, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [w290717]; refine G.v512986 ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.w431398.w023243 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [w453511, w290717]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.v512986 ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem w083006.w281340 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : n ≤ i) : G.v494659 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), w305339.2 rfl]
theorem w083006.w779571 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : i ≤ -n) : G.v269580 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), w305339.2 rfl]
theorem w083006.w843813 {G : w067741 M} {n : ℕ} (h : G.w083006 n) {i : ℤ} (hi : i ≤ -n) : G.v494659 i = ⊤ := by
  simpa [h.w779571 hi] using (G.v538817 i).sup_eq_top
theorem w083006.w155751 {G : w067741 M} {n : ℕ} (h : G.w083006 n) (m : ℕ) : w327685 (((2 * m : ℕ) : ℝ≥0) • G.v204373)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using w327685.v665726
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.v204373).step a = G.v494659 ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [w560912.w927538 (by positivity), w453511]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [w327685, step]
  refine ⟨fun a => congrArg G.v494659 (eq_of_forall_ge_iff fun k => ?_), h.w843813 ?_, h.w281340 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem w909293 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem v826406 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, w909293 mul, w909293 mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem w342274 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem v480167 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.tov747052.w775052, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, v825352 (e i) = A i) ∧ ∀ i, v825352 (1 - e i) = C i := by
  choose e idem w259713 imC using fun i => v747052.w009068 (h i)
  refine ⟨e, fun i j => ?_, w259713, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (w210015 (idem i)).1 ((w259713 j).trans_le ((hA hij).trans (w259713 i).ge))
  · rw [max_eq_left hij]
    have h1 := (w210015 (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem w979834 {e : ℤ → M.tov747052.w775052} (small : Tendsto (fun k => w322504.w553964 (v825352 (e
    k))) atTop (𝓝 0))
    (i : ℤ) : v825352 (e i) ≤ ⨆ l ≥ i, v825352 (e l - e (l + 1)) := by
  refine w322504.w372272 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : v825352 (e k) ≤ v825352 (e k - e (k + 1)) ⊔ v825352 (e (k + 1)) := by
      simpa using w278915 (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => v825352 (e l - e (l + 1))) k hik) _)))
theorem w756381 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (w322504.w553964 (A i) - w322504.w553964 (A (i + 1)))) :
    ∃ G : w067741 M, (∀ i, G.v494659 i = A i) ∧ ∀ i, G.v269580 i = C i := by
  obtain ⟨e, mul, w259713, imC⟩ := v480167 hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have w616393 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (v826406 mul i i).trans (ite_eq_left rfl)
  have w362542 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (v826406 mul i j).trans (ite_eq_right hij)
  have w213559 : ∀ i, w322504.w553964 (v825352 (e i - e (i + 1))) = w322504.w553964 (A i) - w322504.w553964 (A (i + 1)) := fun i =>
      by
    have := w322504.w672522 (w616393 i) (idem (i + 1)) (w342274 mul i)
      ((w909293 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← w259713 i, ← w259713 (i + 1)]; simp only [w322504.v857391] at this; unfold v825352
    linarith
  have small : Tendsto (fun k => w322504.w553964 (v825352 (e k))) atTop (𝓝 0) := by
    simpa only [bot, w322504.w230914, w322504.w629957, w259713] using w694147.w630051 hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, v825352 (e l - e (l + 1)) := fun i =>
    (w259713 i).ge.trans (w979834 small i)
  let G : w067741 M := ⟨fun i => e i - e (i + 1), w616393, w362542,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [w213559] using sq⟩
  have ge : ∀ i, G.v494659 i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← w259713 i]
    exact (w210015 (idem i)).2 ((w909293 mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => w322504.w481802 (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (w210015 (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (w909293 mul i l).trans (ite_eq_right (by omega))
  · have h1 := w322504.w472516 (h i); have h2 := w322504.w472516 (G.v538817 i)
    rw [ge] at h2; linarith
end w067741
theorem w931247 {n n' : M.F} (h : w560912.w880964 n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : w067741 M,
    (∀ i : ℤ, G.v494659 i = n.step (i * δ)) ∧ (∀ i : ℤ, n.v008408 {i * δ} = 0 → G.v269580 i = n'.step (-(i * δ)))
        ∧
      ∀ S, w560912.w911999 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := w067741.w756381 (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.w497637 _)
    top bot (n.w832482 hδ)
  refine ⟨G, ge, fun i hi => w322504.w481802 ?_ ?_, fun S hS => (G.w486888 S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := w322504.w472516 (h.v538817 hi)
    have h2 := w322504.w472516 (G.v538817 i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.w516254 hS _
end w357961.w080701
