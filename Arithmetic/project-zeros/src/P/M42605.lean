module

public import P.M13121
public import P.M62551
public import P.M68071
public import P.M89781
public import P.M26091
public import P.M74183
public import P.M17583
public import P.M03106
public import P.M83637
public import P.M26034

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w894803.w978668

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

section w067722
variable {σ Pl w776805 : Type} (e : w561867 Pl w776805 σ)

theorem w147656 (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [w561867.lo]

theorem w299931 (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [w561867.up]

theorem w540703 (π : Pl) : ¬ e.w417928 (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [w561867.lo, w561867.up] at this

theorem w054057 {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [w561867.lo] using this

variable {M : σ → ℕ}

theorem w258211 (c : Pl → ℤ) (b : Box M) (π : Pl) :
    w137891 e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [w137891, w147656]

theorem w610717 (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.w417928 α) : w137891 e 1 c b α = b α := by
  unfold w137891
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [w561867.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem w471835 (c : Pl → ℤ) (b : Box M) : e.w011110 (w137891 e 1 c b) = e.w011110 b := by
  funext α
  unfold w561867.w011110
  split_ifs with hα
  · rfl
  · exact w610717 e c b hα

theorem w121026 (c : Pl → ℤ) (b : Box M) (π : Pl) : w137891 e 1 c b (e.up π) = b (e.up π) :=
  w610717 e c b (w540703 e π)

theorem w370426 (b : Box M) : w137891 e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold w137891
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem w451117 (c c' : Pl → ℤ) (b : Box M) :
    w137891 e 1 c' (w137891 e 1 c b) = w137891 e 1 (c + c') b := by
  funext α
  unfold w137891
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end w067722

section Step
variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)
  {M m : σ → ℕ}

def w128631 (π : Pl) (w568087 : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  w137891 e 1 (fun π' => if π' = π then w568087 (e.w011110 b, e.w011110 d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem w754663 (π : Pl) (w568087 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    w128631 e π (fun c => -w568087 c) (w128631 e π w568087 b d) d = b := by
  unfold w128631
  rw [w471835, w451117]
  convert w370426 e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def w159677 (π : Pl) (w568087 : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (w128631 e π w568087 c.1 c.2, c.2)
  invFun c := (w128631 e π (fun c' => -w568087 c') c.1 c.2, c.2)
  left_inv c := by simp only [w754663]
  right_inv c := by
    have := w754663 e π (fun c' => -w568087 c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem w535478 [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : w131897 → Box M} {X : w131897 → Box m} (hBX : w369767 (v908891 B X)) (π : Pl)
    (w568087 : Box M × Box m → ℤ) : w369767 (v908891 (fun o => w128631 e π w568087 (B o) (X o)) X) :=
  w369767.comp hBX (v477383.w546029 (w159677 e π w568087))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem w208177 (π : Pl) (w568087 : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    w128631 e π w568087 b d (e.lo π) = b (e.lo π) + ((w568087 (e.w011110 b, e.w011110 d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [w128631, w258211]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem w599962 (π : Pl) (w568087 : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    w128631 e π w568087 b d α = b α := by
  by_cases h : e.w417928 α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [w128631, w258211, hπ]
  · exact w610717 e _ b h

end Step

section w326355
variable {w : w883580.w178017} {Γ₁ w323562 w960810 : Type}

theorem w903232 {Z₁ : w131897 → Γ₁} {w048350 : w131897 → w323562} {w409123 : w131897 → w960810} (hind : Indep Z₁ (v908891 w048350 w409123))
    (hbx : Indep w048350 w409123) {L w608293 w417289 y w409063 : w.A.M.F} (w663594 : w521195 L) (fL : w080701.v050344 Z₁ L) (w126457 : w521195 w608293)
    (w931952 : w521195 w417289) (w375607 : w521195 (w608293 ⊞₂ w417289)) (w623597 : w080701.v050344 w048350 w608293) (w768801 : w080701.v050344 w048350 w417289)
    (w971534 : w080701.v050344 w409123 y) (w922539 : w080701.v050344 w409123 w409063) :
    L ⊞₂ w608293 ⊞₂ w417289 ⊞₂ (y ⊞₂ w409063) = L ⊞₂ (w417289 ⊞₂ w409063) ⊞₂ (w608293 ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, w080701.v050344 w048350 v → w080701.v050344 (v908891 w048350 w409123) v := fun h =>
    v050344.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, w080701.v050344 w409123 v → w080701.v050344 (v908891 w048350 w409123) v := fun h =>
    v050344.mono h fun _ _ hh => congrArg Prod.snd hh
  have w246440 := (w140289 (X := w.A.M.F) (v908891 w048350 w409123)).1
  rw [← (w408906 hind w663594 fL (fb w623597) (fb w768801)).2,
    ← (w408906 hind w663594 fL (w246440.box _ (fb w623597) _ (fb w768801)) (w246440.box _ (fx w971534) _ (fx w922539))).2,
    ← (w986775 hbx w126457 w931952 w375607 w623597 w768801 w971534 w922539).2.2, w661912 (w608293 ⊞₂ y),
    (w408906 hind w663594 fL (w246440.box _ (fb w768801) _ (fx w922539)) (w246440.box _ (fb w623597) _ (fx w971534))).2]

end w326355

section w906674
variable {w : w883580.w178017} {sc : w816080} {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : w561867 Pl w776805 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem w781863 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.w514595 sc (M α) (st' α)) (y₀ : w889322 w (Box m))
    {B : w131897 → Box M} {X : w131897 → Box m} (hBX : w369767 (v908891 B X)) (π : Pl) (w568087 : Box M × Box m → ℤ)
    (hκ : ∀ c, |(w568087 c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (v908891 (fun o => e.w011110 (B o)) (fun o => e.w011110 (X o))) ≤ sc.G) :
    dist ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y B ⊞₂ (w062687 1 e.w011110 y₀).Y X)
      ((w062687 1 e.w011110 (w889322.v361912 fun α => (J' α).tow223076.tow889322)).Y (fun o => w128631 e π w568087 (B o) (X o)) ⊞₂
        (w062687 1 e.w011110 y₀).Y X) ≤
      50 * sc.e + 20 * w176568 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : w131897 → Box M := fun o => w128631 e π w568087 (B o) (X o) with hB'
  have hB'X : w369767 (v908891 B' X) := w535478 e hBX π w568087
  have hB : w369767 B := hBX.v206528
  have hX : w369767 X := hBX.snd
  have hB' : w369767 B' := hB'X.v206528
  let w706793 : w131897 → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let w933505 : w131897 → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have w217862 : w369767 (v908891 (fun o => B o β) w706793) := w369767.comp hBX (v477383.w546029 sp)
  have w997093 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = w706793 := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact w599962 e π w568087 (B o) (X o) γ.2
  have w592597 : w369767 (v908891 (fun o => B' o β) w706793) := by
    have := w369767.comp hB'X (v477383.w546029 sp)
    rw [← w997093]
    exact this
  have hind : Indep (fun o => B o β) w706793 := w217862.v255836
  have w105903 : Indep (fun o => B' o β) w706793 := w592597.v255836
  have w117570 : w369767 (fun o => B o β) := w217862.v206528
  have w055530 : w369767 (fun o => B' o β) := w592597.v206528
  have hBc := (w834876 (E := fun α o => B o α)).1 hB
  have w344089 := (w834876 (E := fun α o => B' o α)).1 hB'
  have hbx : Indep w933505 X := Indep.mono hBX.v255836 (fun ω ω' h => by simp only [w933505, h]) fun _ _ h => h
  have w663368 : w704569 (fun o => e.w011110 (B o)) w933505 := by
    intro ω ω' h
    funext α
    unfold w561867.w011110
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have w899190 : w704569 (fun o => e.w011110 (X o)) X := fun _ _ h => by simp only [h]
  have w085871 : Loc (fun o => e.w011110 (B o)) := hB.1.comp e.w011110
  have w015129 : Loc (fun o => e.w011110 (X o)) := hX.1.comp e.w011110
  have w806756 : Indep (fun o => e.w011110 (B o)) (fun o => e.w011110 (X o)) :=
    Indep.mono hBX.v255836 (fun _ _ h => by simp only [h]) w899190
  have hW' : (fun o => e.w011110 (B' o)) = fun o => e.w011110 (B o) := funext fun o => w471835 e _ _
  have w638893 : w704569 (v908891 (fun o => e.w011110 (B o)) (fun o => e.w011110 (X o))) w706793 := by
    intro ω ω' h
    have h1 : w933505 ω = w933505 ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (w663368 ω ω' h1) (w899190 ω ω' h2)
  have w828527 : ∀ α (hα : α ≠ β), w080701.v050344 w933505 ((J' α).Y fun o => B o α) := fun α hα =>
    v050344.mono ((J' α).tow223076.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have w599816 : w381257 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      w381257 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold w381257
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => w599962 e π w568087 (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : w131897 → Box M), w369767 B₀ → w381257 Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ w381257 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (w834876 (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := w525773 (W := w.A.tow058570) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).tow223076.w252960 w (hc.1 α), (J' α).tow223076.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact w665105 hK (Finset.notMem_erase β _) fun i _ => hxK i
  set w608293 := w381257 (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with w654890
  have w623597 : w080701.v050344 w933505 w608293 := (w140289 w933505).1.w381257 fun α hα => w828527 α (Finset.ne_of_mem_erase hα)
  have w953783 : w560912.v463997 w608293 = 0 :=
    w382996 _ _ fun α _ => (J' α).tow223076.mean _ (hBc.1 α)
  have w931952 := w386961 (W := w.A.tow058570) w085871
  have w127429 := w386961 (W := w.A.tow058570) w015129
  have w375607 : w521195 (w608293 ⊞₂ w851296 w.A.tow058570 fun o => e.w011110 (B o)) :=
    w518011 (by rw [w560912.w115079, w953783, w931952.v463997, add_zero])
  have w768801 : w080701.v050344 w933505 (w851296 w.A.tow058570 fun o => e.w011110 (B o)) := v050344.mono (w866599 w085871) w663368
  have w922539 : w080701.v050344 X (w851296 w.A.tow058570 fun o => e.w011110 (X o)) := v050344.mono (w866599 w015129) w899190
  have w971534 : w080701.v050344 X (y₀.Y X) := y₀.fix X hX
  have w180622 := w903232 (w048350 := w933505) (w409123 := X) hind hbx ((J' β).tow223076.w252960 w w117570)
    ((J' β).tow223076.fix _ w117570) (w518011 w953783) w931952 w375607 w623597 w768801 w971534 w922539
  have w651116 := w903232 (w048350 := w933505) (w409123 := X) w105903 hbx ((J' β).tow223076.w252960 w w055530)
    ((J' β).tow223076.fix _ w055530) (w518011 w953783) w931952 w375607 w623597 w768801 w971534 w922539
  rw [← (w878789 w806756).1] at w180622 w651116
  have hshift : (fun o => B' o β) = v156606 (fun o => B o β)
      (w568087 ∘ v908891 (fun o => e.w011110 (B o)) (fun o => e.w011110 (X o))) := by
    funext o
    exact w208177 e π w568087 (B o) (X o)
  show dist ((w381257 Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w011110 (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w011110 (X o)))
    ((w381257 Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w011110 (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w011110 (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', w599816, hW', w180622, w651116]
  refine le_trans (w933315 _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine w178017.w514595.w703757 w (J' β) w117570 (w085871.v908891 w015129)
    (Indep.mono hind (fun _ _ h => h) w638893) hH w568087 ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have w646646 : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ w646646.ne']
    exact hκ c


end w906674
end w920300.w502244.w894803.w978668
