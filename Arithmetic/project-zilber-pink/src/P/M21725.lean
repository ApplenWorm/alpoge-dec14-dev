module
public import P.M25680
public import P.M66618
public import P.M18102
public import P.M19620
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w858818

theorem w918122 (w : w178017 L) {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : w.W.M.F) := fun g _ => w834850 g

theorem w019281 (w : w178017 L) : w521195 (0 : w.W.M.F) := by
  have h0 : w521195 (w851296 w.W (fun _ : w131897 => ())) := w386961 ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.w038301).2.2 0 _ h0
  rwa [w903466.v720974] at this

theorem w398724 (w : w178017 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, w521195 (u i)) :
    w521195 (w381257 s u) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => exact w019281 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.w038301).2.1 _ _ (hu a) ih

theorem w159782 {m0 w255117 q : ℕ} [NeZero w255117] (hd : m0 ∣ w255117) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod w255117)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem w476765 {D : Type} [Fintype D] {m0 M v₁ w255117 q : ℕ} [NeZero w255117] (hA : w255117 = m0 * M * v₁)
    (Y : w131897 → w778835 D q) :
    w704569 (fun o => w050270 m0 M v₁ w255117 (Y o)) (fun o => w035907 w255117 (Y o)) := by
  intro o o' h
  have h' : w035907 w255117 (Y o) = w035907 w255117 (Y o') := h
  have hd : m0 ∣ w255117 := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [w050270]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [w159782 (w255117 := w255117) hd (Y o j), w159782 (w255117 := w255117) hd (Y o' j)]
  exact congrArg (fun t : ZMod w255117 => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end w858818

namespace w600696

theorem w999985 (D : w656129 w c c₁ k κ w255117 w875734) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : w816080}
    (hs : w796301 D a s) (h₁ : w440013 s s₁) (hU : w652830 w s sU)
    (w412579 : ∀ α, w.w514595 s₁ 1 (w255117 α) (D.g.w771401 (D.iA α) (D.w563421 α)))
    (JB : ∀ α, w.w514595 s D.σ w875734 ((D.w785716 α).w114037 (D.iA α)))
    (w170529 : ∀ α, w.w514595 s D.σ (w255117 α) ((D.w785716 α).w114037 (D.iA α)))
    (J : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324))
    (α : κ) (Y : w131897 → w778835 w.D w875734) (hY : w369767 Y) :
    dist ((((w412579 α).Y (fun o => w035907 (w255117 α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        w851296 w.W (fun o => w625435 (w255117 α) (D.v' α) (Y o)))) ⊞₂ w851296 w.W (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)))
      (w.w713064 (J α) (fun o => w645413 w.m0 (D.M α) (Y o)) ⊞₂
        w851296 w.W (fun o => w521362 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.w175832
  have : NeZero w.m0 := w106523 D
  obtain ⟨-, -, -, -, -, -, -, -, w080981⟩ := hs
  obtain ⟨w709795, w563930, w952356, w310858, w142746, w596979, w443357, w750563⟩ := h₁
  obtain ⟨w184800, w371901, w144738, hUY, hUT, w289783, -, w983949, w451519, w002550, w120466⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, w881279⟩ := w080981
  obtain ⟨-, -, w874779, w691213, -⟩ := hW
  have w879478 : (100 : ℝ) ≤ s.T := s.w487912
  have w857782 : (1 : ℝ) ≤ s.T := by linarith
  have w251034 : w.w809109 ≤ s.T := by
    by_cases h : w.w809109 ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans w881279
  have w195375 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) w195375
  have w944431 : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ w857782 (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) w813904 a)
  have w352372 : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.w809109 < s.lo := lt_of_le_of_lt w251034 w352372
  have hm0 : (w.m0 : ℝ) ≤ w.w809109 := w.w949725.w243462
  have hA : w255117 α = w.m0 * D.M α * D.v₁ := by
    rw [D.w387922 α]; simp only [w656129.M, w656129.N₀]; ring
  have hq : w875734 = w255117 α * D.v' α := D.w228705 α
  obtain ⟨w830817, w711886, hlt⟩ := w250976.1 (w790740 hA hq hY)
  obtain ⟨w149650, w498660, w839820⟩ := (w250976 (E := fun o => w645413 w.m0 (D.M α) (Y o))
    (E' := v908891 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)) (fun o => w625435 (w255117 α) (D.v' α) (Y o)))).1
    (w381803 hA hq hY)
  obtain ⟨w818464, -, hct⟩ := w250976.1 w498660
  have hAN := (w412579 α).tow223076.w252960 _ w830817
  have hAF := (w412579 α).tow223076.fix _ w830817
  have hBN := (w170529 α).tow223076.w252960 _ w830817
  have w842139 := (w170529 α).tow223076.fix _ w830817
  have w908193 := (w.toExt.w038301).2.1 _ _ hAN hBN
  have w146557 := (Eqv.box (w412579 α).eqv (w170529 α).eqv).v062926 w830817
  have w822020 := w866599 (W := w.W) w711886.1
  have w984428 := w866599 (W := w.W) w818464.1
  have w946535 := w386961 (W := w.W) w818464.1
  have w145337 := w984428.mono (w858818.w476765 hA Y)
  have w165322 := (w.toExt.w038301).2.1 _ _ w908193 w946535
  have w986238 := (w986775 hlt hAN hBN w908193 hAF w842139 (w858818.w918122 w _) w822020).2.2
  simp only [w360789, w305512] at w986238
  have w779527 := (w986775 hlt w908193 w946535 w165322 w146557 w145337 w822020 (w858818.w918122 w _)).2.2
  simp only [w360789] at w779527
  have w269173 := (w231883.w886122 w (J α)).v062926 w149650
  have hMN : w521195 (w.w713064 (J α) fun o => w645413 w.m0 (D.M α) (Y o)) :=
    w858818.w398724 w _ _ fun τ' => (J α τ').tow223076.w252960 _ w149650
  have w368368 := w984428.mono (fun o o' h => congrArg Prod.fst h :
    w704569 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o))
      (v908891 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)) (fun o => w625435 (w255117 α) (D.v' α) (Y o))))
  have w597957 := w822020.mono (fun o o' h => congrArg Prod.snd h :
    w704569 (fun o => w625435 (w255117 α) (D.v' α) (Y o))
      (v908891 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)) (fun o => w625435 (w255117 α) (D.v' α) (Y o))))
  have w382967 := (w986775 w839820 hMN (w858818.w019281 w) (by rwa [w360789]) w269173
    (w858818.w918122 w _) w368368 w597957).2.2
  simp only [w360789, w305512] at w382967
  have hk := w338871 (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := w875734) hA hq
  have key : ∀ x y : w778835 w.D w875734, w521362 w.m0 (D.M α) (D.v₁ * D.v' α) x = w521362 w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (w050270 w.m0 (D.M α) D.v₁ (w255117 α) x, w625435 (w255117 α) (D.v' α) x) =
        (w050270 w.m0 (D.M α) D.v₁ (w255117 α) y, w625435 (w255117 α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : w704569 (v908891 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)) (fun o => w625435 (w255117 α) (D.v' α) (Y o)))
      (fun o => w521362 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have w586463 : w704569 (fun o => w521362 w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (v908891 (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o)) (fun o => w625435 (w255117 α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (w878789 (W := w.W) hct).1, w715882 hPR w586463] at w382967
  have h1 := w.w943301 s w251034 hlo (D.w228705 α) (JB α) (w170529 α) Y hY
  have h2 := w.w938324 s s₁ sU D.g w709795 w563930 w952356 w310858 w142746 w596979 w443357 w750563 w251034 hUT.ge w184800 w371901 w144738 hUY
    w289783.le w451519 w002550 (by rw [w983949, hUT]) w120466 D.σ (D.w785716 α) (D.iA α) (D.w563421 α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [w289783]; exact (J α 1).hat) (w412579 α) (w170529 α) (J α) Y hY
  refine (dist_triangle _ ((((w412579 α).Y fun o => w035907 (w255117 α) (Y o)) ⊞₂ ((w170529 α).Y (fun o => w035907 (w255117 α) (Y o)) ⊞₂
    w851296 w.W (fun o => w625435 (w255117 α) (D.v' α) (Y o)))) ⊞₂ w851296 w.W (fun o => w050270 w.m0 (D.M α) D.v₁ (w255117 α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [w986238, w779527, ← w382967]
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end w600696
end w883580.Field.v690086
