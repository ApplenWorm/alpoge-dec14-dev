module
public import P.M28963
public import P.M90102
public import P.M47067

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w302271
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w814766 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance w301343 {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (w814766 q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [w814766] <;> infer_instance

def w975834 {ι : Type} (a₀ a₁ : w354910 L) (a : ι → w354910 L) : Option (Option ι) → w354910 L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def w946805 {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : w131897 → w778835 D q₀) (X₁ : w131897 → w778835 D q₁)
    (X : ∀ z, w131897 → w778835 D (q z)) : ∀ i, w131897 → w778835 D (w814766 q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem w990789 (E : w541013 L) {m q : ℕ} {a : w354910 L} (h : E.w323743 m a q) :
    w733139 E.w E.sc E.w229224 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩

theorem w998972 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : w354910 L)
    (a : ι → w354910 L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : w131897 → w778835 E.w.D q₀) (X₁ : w131897 → w778835 E.w.D q₁) (X : ∀ z, w131897 → w778835 E.w.D (q z))
    (hF : ∀ i, E.w323743 m (w975834 a₀ a₁ a i) (w814766 q₀ q₁ q i)) (hU : E.w295295 (w946805 X₀ X₁ X)) :
    E.ℛ.w293067 a₀ q₀ X₀ ⊞₂ E.ℛ.w293067 a₁ q₁ X₁ ⊞₂ E.w158919 a q X =
      E.w158919 (w975834 a₀ a₁ a) (w814766 q₀ q₁ q) (w946805 X₀ X₁ X) := by
  classical
  have := E.w.w175832
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.w293067 (w975834 a₀ a₁ a i) (w814766 q₀ q₁ q i) (w946805 X₀ X₁ X i) with hu
  obtain ⟨w969483, w418712⟩ := (w834876 (E := fun i => w946805 X₀ X₁ X i)).1 hU
  have hN : ∀ i, w521195 (u i) ∧ v050344 (w946805 X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.w252960 _ (w990789 E (hF i)) (hF i).2.2.2.2 (w969483 i),
      E.ℛ.fix _ (w990789 E (hF i)) (hF i).2.2.2.2 (w969483 i)⟩
  let Z : Option (Option ι) → w131897 → (Σ i, w778835 E.w.D (w814766 q₀ q₁ q i)) := fun i ω => ⟨i, w946805 X₀ X₁ X i ω⟩
  have hfix : ∀ i, v050344 (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have w520289 : w380137 fun i : (Finset.univ : Finset (Option (Option ι))) => w946805 X₀ X₁ X i.1 := by
    refine ⟨fun i => w418712.1 i.1, fun cc => ?_⟩
    have h1 := w418712.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), w946805 X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, w946805 X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => v780494 fun ω => w946805 X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have w512847 : w380137 fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    w883580.w908958 w520289 (fun α x => (⟨α.1, x⟩ : Σ i, w778835 E.w.D (w814766 q₀ q₁ q i)))
  have w947021 : w703576.w517465 Finset.univ u :=
    w703576.w526740 w512847 (fun i _ => ⟨(hN i).1, hfix i⟩)
  have w181343 : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold w541013.w158919
  change _ = w381257 Finset.univ u
  rw [w947021.w431323 (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), w181343,
    (w947021.mono (Finset.subset_univ _)).map]
  rfl

theorem v728609 (E : w541013 L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem w597114 (E : w541013 L) {m r e : ℕ} (h : E.v886155 m r (E.P ^ e)) (h' : E.v886155 m r (E.P ^ e * E.Υ ^ 4)) :
    E.v886155 m r (E.P ^ e * E.Υ ^ 2) := by
  have w053036 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w053036 (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ w053036
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem v220082 {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem w180589 (E : w541013 L) {ι : Type} {r e : ℕ} (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : w131897) :
    E.v163401 r (w946805 (q := fun _ => E.P ^ e) (E.w947723 X Y)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.v163401 r (w946805 (q := fun _ => E.P ^ e) (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have w110546 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
    have w469865 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
    funext j
    change E.v163401 (q := E.P ^ e * E.Υ ^ 2) r (E.w947723 X Y) o j =
      E.v163401 (q := E.P ^ e * E.Υ ^ 4) r (E.w947723 (E.w302592 r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [w338991.w662881, w338991.w662881]
    simp only [w541013.w947723, w541013.w302592]
    rw [v220082 w110546, v220082 w469865, map_add, map_add, map_natCast, map_natCast, w338991.w662881,
      ← v220082 w110546]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end w920300.w541013.w302271

end
