import P.M57609
import P.M07586
import P.M89801

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 v080436 w207321 w478944 v957874 w344779 w733344 w340883 w957165 v834982)
open w357961.w560388.w779380.w602720 (w847327 w336172 w949993
  w525428 w888395 w570403 w945650)

section Sets
variable {B : Type}

private theorem w751150 (P : w478944) : P.w178482 \ P.w682062 = P.w178482 ∩
    ((⋃ β : B, {ω : v080436 B | P.A + P.Δ ≤ w340883 ω β}) ∪ ⋃ β : B, {ω : v080436 B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [w478944.w178482, w478944.w682062, w478944.w207015, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨w573381, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (w573381 β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem w193239 (P : w478944) : (P.w682062 : Set (v080436 B)) ⊆ P.w178482 :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section w079728
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

private theorem w600197 (X : w207321 p Ω j κ) (P : w478944) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.v436134 P) = X.v436134 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → w847327 X.C g {ω | c ≤ v957874 s t ω} := fun s t c h =>
    ⟨w336172 s t c, by rw [← X.w536150, hg, X.fix z s t c h]⟩
  have v : ∀ β c, w847327 X.C g {ω | c ≤ w340883 ω β} := fun β c => by
    simpa only [w888395] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, w847327 X.C g {ω : v080436 B | c ≤ (ω β).2} := fun β c => by
    simpa only [w525428] using level 0 (Pi.single β 1) c zero_le
  have M : w847327 X.C g P.w178482 := by
    have : P.w178482 = ⋂ β : B, ({ω : v080436 B | P.A ≤ w340883 ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [w478944.w178482]
    rw [this]
    exact .v189769 fun β => (v β P.A).v003453 (x β 0)
  have K : w847327 X.C g (P.w178482 \ P.w682062) := by
    rw [w751150]
    exact M.v003453 ((w847327.v021713 fun β => v β _).v005054 (w847327.v021713 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem w668826 (X : w207321 p Ω j κ) (P : w478944) {E : Set (v080436 B)}
    (hE : MeasurableSet E) :
    w553964 (X.C.cell E ⊓ X.M P) - w553964 (X.C.cell E ⊓ X.v436134 P) = (w733344 j κ).real (E ∩ P.w682062) := by
  have hM := P.w352401 (B := B)
  have hK := hM.diff (P.w041753 (B := B))
  rw [w207321.M, w207321.v436134, ← X.C.w391559 _ _ hE hM, ← X.C.w391559 _ _ hE hK,
    w570403 X (hE.inter hM), w570403 X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (w193239 P))
      (hE.inter P.w041753)]
  ring

private theorem w064260 (X : w207321 p Ω j κ) (P : w478944) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    w553964 (X.Y z s t c ⊓ X.M P) - w553964 (X.Y z s t c ⊓ X.v436134 P) =
      (w733344 j κ).real ({ω | c ≤ v957874 s t ω} ∩ P.w682062) := by
  obtain ⟨g, len, hg, hM, hK⟩ := w600197 X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.w536150]
  exact w668826 X P (w336172 s t c)
end w079728

private theorem w170257 {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w646443 p)}
    {f : M.tov747052.w775052} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.tov747052.w775052).1) fun x => ?_
  calc (↑u⁻¹ : M.tov747052.w775052).1 ((u : M.tov747052.w775052).1 x)
      = ((↑u⁻¹ * ↑u : M.tov747052.w775052)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem w951539 : w976117 := by
  intro _ shift len w721853 w278090 p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (w560388.w846893.v973332 dep)
  set P := v394629 b n a e σ
  obtain ⟨w458523, w174694, -⟩ := w278090 p ι dep n a e σ S
  have hKM : S.X.v436134 P ≤ S.X.M P := w458523.trans w174694
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    w170257 ((shift p ι dep S.Z.tow404550).2 _ (hd.w265309 z))
  set U := v834982 dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (w560388.w846893.v973332 dep → ℕ) :=
    {t | ∑ β ∈ U, (w614340 p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (w344779 U) 0 c
  have hQ : (S.Z.G.v121055 H).v945542 f ≤ S.Z.L.lift Y := by
    refine (Sub.w702029 f).l_le (S.Z.G.v796781 fun t ht => (Sub.w702029 f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - w614340 p t β) +
        ∑ β ∈ U, (w614340 p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (w614340 p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have w107008 : S.Z.L.lift Y ≤ S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ)) := by
    rw [← S.Z.L.w895121 Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le w458523)
  simp only [w128386.v452872, w185648]
  refine ⟨sup_le (hQ.trans w107008) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (w957165 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G (w614340 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.v436134 P) (S.X.v129527 P) (sup_le inf_le_right hKM)).1 le_sup_right w458523 w174694).2
  have join : Y ⊓ S.X.M P ⊔ S.X.v436134 P ⊔ S.X.v129527 P = S.X.M P ⊓ Y ⊔ S.X.v129527 P := by
    rw [sup_assoc, sup_eq_right.2 w458523, inf_comm]
  rw [join, S.Z.L.w895121] at two
  have w658714 := (S.Z.L.length Y).2
  have w059521 := w064260 S.X.tow207321 P (fun β => z β.1.1) (w344779 U) 0 c
  set E' := {ω : v080436 (w560388.w846893.v973332 dep) | c + 9 * U.card ≤ v957874 (w344779 U) 0 ω}
  have mE' : MeasurableSet E' := w336172 _ _ _
  have w507258 := (S.Z.L.length (S.X.C.cell E')).1
  have w797250 := w668826 S.X.tow207321 P mE'
  have w903181 : ∀ ω : v080436 (w560388.w846893.v973332 dep), v957874 (w344779 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [w949993, w945650]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.v121055 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.w020777 fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, w337904⟩ := ht
    have w745081 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← w903181]; exact hω
    have w038678 : ∀ β ∈ U, w614340 p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (w337904 β)).1
      simp only [w478944.y] at this
      linarith
    have total := Finset.sum_le_sum w038678
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (w614340 p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have w186602 : w553964 ((S.Z.G.v121055 H).v945542 f) = w553964 (S.Z.G.v121055 H) :=
    w904066.w345205 inj _
  have w465117 := w168669 hsub
  have w633877 := w721853 _ (w957165 dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ v957874 (w344779 U) 0 ω} ∩ P.w682062 ⊆ (E' ∩ P.w682062) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ v957874 (w344779 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have w399353 : c ≤ v957874 (w344779 U) 0 ω := hω
      rw [w903181] at w399353 deep
      exact .inr ⟨w399353, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := w733344 (w957165 dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have w881442 := w919496.w668624 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.v129527 P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.v129527 P)) ((S.Z.G.v121055 H).v945542 f ⊔ S.Z.L.lift (S.X.v129527 P))
  have sup := w919496.w650781 (S.Z.L.lift Y) ((S.Z.G.v121055 H).v945542 f) (S.Z.L.lift (S.X.v129527 P))
  have w891906 : w919496.rel (S.Z.L.lift Y) ((S.Z.G.v121055 H).v945542 f) =
      w553964 (S.Z.L.lift Y) - w553964 ((S.Z.G.v121055 H).v945542 f) := by
    rw [w919496.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end w439130.w873140
