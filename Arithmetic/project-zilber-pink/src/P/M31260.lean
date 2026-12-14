import P.M31695

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def w576900 (cls : w263970) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : v974137 g r M 𝔲) 𝔮 T₀, w668408 𝔮 T₀ → v482476 g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (w059429 (w457624 g r M) (v460018 𝔮 T₀)) → w457948 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)) q, (∀ m, p m ∈ w982834 g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ w059429 (w457624 g r M) (v460018 𝔮 T₀)) → D.w977758 F.w340002 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.w342001 (D.v807956 F.w340002 q) ≤ D.w342001 (D.v807956 F.w340002 (p m))

theorem w986300 (l : w326116) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : v482476 g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, w155687 A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.w057649 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.w057649 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.w057649 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem w776256 (G : w486896) (l : w326116) {M : ℕ} {𝔲 : Sub r} {D : v974137 g r M 𝔲} (ha : D.w851393) {T : w300491 (g + r)}
    (hT : T ∈ w982834 g r) : D.w342001 (D.v807956 F.w340002 T) = (w457948 (w240665 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.w627172 T := by
  have e : D.w627172 T = D.w293545 (D.v807956 F.w340002 T) := rfl
  rw [v974137.w523262 G ha.1 F.w340002 hT, ← v974137.w090634 l ha hT, e]; push_cast; ring

theorem v791119 (G : w486896) (l : w326116) {cls : w263970} (st : v240138 cls) {M n : ℕ} (alg : ∀ 𝔲 (D : v974137 g r M 𝔲), D.w851393)
    (ih : w576900 cls g r M n) {𝔲 w200115 : Sub r} {D : v974137 g r M 𝔲} {D₁ : v974137 g r M w200115} {𝔮 w735951 𝔟 w271382 : Lie (g + r)}
    {T₀ q q' : w300491 (g + r)} (h₀ : w668408 𝔮 T₀) (hn : w457948 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : w735951 ≤ 𝔮)
    (s : v811615 w735951 𝔟 w271382 w200115) (hu : v482476 g 𝔲 ≤ 𝔟) (hc : cls g r M w200115 (w059429 (w457624 g r M) (v460018 𝔮 T₀))) (hq : w668408 w735951 q)
    (hb : Module.finrank ℚ 𝔲 < w457948 𝔟 q) (w : q' ∈ v460018 𝔟 q) (w564880 : w668408 w271382 q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → w300491 (g + r)}
    (lim : D₁.w977758 F.w340002 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ v460018 𝔟 (a m) ∧ a m ∈ w982834 g r ∧ w668408 w271382 (a' m) ∧
      D₁.w627172 (a' m) = 0 ∧ w457948 𝔟 q + D₁.w627172 q' + D.w627172 (a m) ≤ w457948 (𝔟 ⊓ w240665 𝔲 (a m)) (a m) + D.w627172 q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.w342001 (D.v807956 F.w340002 q) ≤ D.w342001 (D.v807956 F.w340002 (a m)) := by
  obtain ⟨a'', h1, h2⟩ := w661483 (P := fun x => w668408 w271382 x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.w977758 F.w340002 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨w930791 _ _ (h1 m).1, w930791 _ _ (h1 m).1⟩)
  obtain ⟨m1, w066881, -⟩ := l.w536013 g r _ _ _ 𝔲 w200115 q q' s hu hq w w564880
  have e1 := h₀.w796677 l (hq.up le h₀.2.1)
  have e2 := w177861 le q
  have w694113 := w177861 (inf_le_left : 𝔟 ⊓ w240665 𝔲 q ≤ 𝔟) q
  have := ih w200115 D₁ w271382 q' w564880 (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (w253176 _ fun T h => h₀.w784722.2
      ((w564880.w784722.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => w884074 _ (w564880.w784722.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, w838305, w862646, w023185, w330657⟩ := h
  have am : w668408 w735951 (a m) := ⟨w838305, hq.2.1, by
    simpa using (v015092 w735951).sub_mem (w819045 s.le.2.2.1 w862646.2.2) (w819045 s.le.1 x1.2)⟩
  obtain ⟨w894543, -⟩ := l.w536013 g r _ _ _ 𝔲 w200115 _ _ s hu am x1 w862646
  rw [e, w776256 G l (alg _ _) w564880.1, w776256 G l (alg _ _) w862646.1] at hm
  rw [w776256 G l (alg _ _) hq.1, w776256 G l (alg _ _) w838305]
  omega

theorem w495463 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (w916033 : w780877) (wz : w166946) (w557745 : w943397) : w226838 := by
  intro cls st ar g
  refine w143928.mono (w143928.v873474 (b.w043067 g) (w143928.v873474 (b.w866508 g) (w143928.v873474 (b.w817102 g) (w143928.v873474 (wz g) (w143928.v873474 (w557745 g)
    (w143928.v873474 (b.w091004 g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, w557745, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : v974137 g r M 𝔲), D.w851393 := al r
  have w841755 := b.w860498 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → w300491 (g + r)) => w916033 g r M c 𝒯 hg F.w340002 𝒰 p inferInstance le_rfl
  have w776018 : ∀ 𝔲 (D : v974137 g r M 𝔲), ∀ T ∈ w982834 g r, D.w627172 T = v857391 F.w340002 (D.θ T) := fun 𝔲 D T hT =>
    (((b.w946606 g r M c 𝒯 hg 𝔲 D).2.1 F.w340002).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, w576900 cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.w556812 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := w177861 hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, w668408 (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → v482476 g 𝔲 ≤ 𝔟 → ∃ w271382 w200115, v811615 (𝔮 ⊓ 𝔟.normalizer) 𝔟 w271382 w200115 ∧
          cls g r M w200115 (w059429 (w457624 g r M) (v460018 𝔮 T₀)) ∧ Nonempty (v974137 g r M w200115) := fun 𝔟 T hT h1 h2 => by
        have w592850 := hT.up inf_le_left h₀.2.1
        obtain ⟨w271382, w200115, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left w592850 (by rw [h₀.w898133 w592850])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨w271382, w200115, s, c', mu r w200115 (w986300 l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → w300491 (g + r)) q, (∀ m, p m ∈ w982834 g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ w059429 (w457624 g r M) (v460018 𝔮 T₀) ∧ 0 < D.w627172 (p m)) → D.w977758 F.w340002 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.w342001 (D.v807956 F.w340002 q) ≤ D.w342001 (D.v807956 F.w340002 (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.w627172 (p m) = z)
          (Set.finite_Iic (D.w627172 q))).1 (hl.mono fun m h => ⟨_, D.w522308 G (w540491 (w434812 _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := w661483 (P := fun x => w668408 𝔮 x ∧ D.w627172 x = z)
          (Q := fun m x => D.v807956 F.w340002 x = D.v807956 F.w340002 (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, w337609⟩ := h
            have : D.v807956 F.w340002 (p m) = D.v807956 F.w340002 T := by rw [e]; exact w706215 _ (D.w626171 G l hγ hT.1)
            exact ⟨T, ⟨h₀.w784722.1 hT, by rw [← w337609]; unfold v974137.w627172; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, w747348, w583709, w462446, w810668, w623347, w355749⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨w271382, w200115, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ w462446 w583709 w747348
        obtain ⟨a, a', q', w, w564880, lim', w521630⟩ := w355749 w271382 w200115 D₁ s
        have w737769 : D.w977758 F.w340002 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact w930791 _ _ (h1 m).1.1, by rw [h]; exact w930791 _ _ (hp m)⟩)
        have := v791119 G l st alg ih (D := D) h₀ hn inf_le_left s w747348 c' w462446 w623347 w w564880 lim' (a := a) (w521630.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.w627172 (a m) = z := by rw [← (h1 m).2]; unfold v974137.w627172; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [w810668.w175212 w737769]
        filter_upwards [this, w521630, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.w627172 (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := v974137.w880715 G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.w060384 _)
      have w772680 : D.v807956 F.w340002 q ⊆ w059429 (w457624 g r M) (v460018 𝔮 T₀) := w540491 cS (lim.v509008 cS ev)
      have w260135 := G.f.w508321 _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.v383889 (D.v807956 F.w340002 q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := w661483 (P := fun x => x ∈ D.v807956 F.w340002 q ∧ 0 < D.w627172 x)
          (Q := fun m x => p m ∈ D.v807956 F.w340002 x ∧ D.w342001 (D.v807956 F.w340002 x) ≤ D.w342001 (D.v807956 F.w340002 (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, w247127, w187560, w850106, w392929, w705478⟩, h0⟩ := hm
            obtain ⟨x, x1, w838305⟩ := w260135.1 W F.w340002 w247127 w178316
            have e : D.w293545 W ≤ D.w293545 (D.v807956 F.w340002 x) := D.w522308 G w838305
            have w574061 : D.w293545 (D.v657442 x) ≤ D.w293545 (D.v657442 (p m)) + D.w293545 W := w705478 x x1
            have e0 : D.w293545 (D.v807956 F.w340002 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨w850106 x1, lt_of_lt_of_le w392929 e⟩, w838305 w187560, ?_⟩
            rw [v974137.w523262 G hs F.w340002 (w850106 x1).1, v974137.w523262 G hs F.w340002 (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨w772680 (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, w823203⟩ := w823449 (D.w318652 G) (w434812 (w982834 g r) D.θ F.w340002 q) F.w340002.zero_mem
      obtain ⟨E, w926895, E2, w209888⟩ := w279180 (t1.insert _) (Set.insert_subset (w005768 hM) t2)
      have w246706 : F.v556251 (w982834 g r) (F.w704162 D.θ E) (D.v807956 F.w340002 q) :=
        w467120 ((Set.subset_insert _ _).trans E2) w823203
      have w111714 := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ w926895 w111714 w246706 ((st _ _ _ _ _ hc D.symm).1 _ w772680)
      have w014151 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.w340002 := h.mono fun m h0 =>
        (w918285 k.hRK (D.v164908 (hp m))).1 (by rw [← w776018 _ _ _ (hp m)]; omega)
      have w645496 := G.f.w913482 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.v089376 (w982834 g r) D.θ σ (p m) p' →
        ∀ d, F.w047238 E d (D.θ p') → D.w632472 (D.v657442 p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.w303505 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (w557745 r 𝔲 D) E (w178316.mono w209888).to_subtype w111714 _ w246706 c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.v657442 (p m)) fin).1 (by
          filter_upwards [hl, w014151, hj, hx] with m x1 w838305 w862646 w023185
          exact ⟨_, ⟨p m, x1, fun c₀ i => w318787 E (w838305 c₀ i), w862646, rfl, w023185⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have w763186 : D.w060384 S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have w571447 : q ∈ S := lim.v509008 (v974137.w880715 G hs w763186) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.w293545 (D.v657442 q) ≤ D.w293545 S := D.w522308 G ((hs.least q lim.1).2 ⟨w763186, w571447⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.w293545 (D.v807956 F.w340002 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [v974137.w523262 G hs F.w340002 lim.1, v974137.w523262 G hs F.w340002 (hp m), ← e]
        omega
      obtain ⟨𝒩, w036739, w610743⟩ := w293358 G l hg w841755 h₀ c₁
      have w206100 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ w557982 ∈ 𝒩, ∃ x, (w668408 𝔮 x ∧ w496948 w557982 x ∧ v482476 g 𝔲 ≤ w557982 ∧
          v460018 w557982 x ⊆ v460018 (w240665 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < w457948 w557982 x ∧ D.w627172 x = 0 ∧ x ∈ D.v807956 F.w340002 q) ∧
          D.v807956 E x = D.v807956 E (p m) ∧ D.w293545 (D.v657442 x) = D.w293545 (D.v657442 (p m)) := by
        filter_upwards [hl, w014151, hj, hx] with m x1 w838305 w862646 w023185
        simp only [not_forall] at w023185
        obtain ⟨σ, hσ, p', c1, d, hd, w597550⟩ := w023185
        obtain ⟨d1, d2⟩ := (w645496.2.2 σ (hσ _ w111714)).2 _ _ c1
        obtain ⟨d3, w485701⟩ := d2 E hσ
        obtain ⟨w531433, w644158⟩ := w485701 _ w246706
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, w570428, w074350, w809400, w888237⟩ := (hA d p' (w531433.1 x1) hd fun j => w862646 (w644158 j)).resolve_left w597550
        obtain ⟨e1, e2⟩ := (w645496.2.2 σ' (hσ' _ w111714)).2 _ _ c2
        obtain ⟨w694113, w033666⟩ := e2 E hσ'
        have v'' := (w033666 _ w246706).1.1 (w531433.1 x1)
        obtain ⟨w557982, m', γ, hγ, g1, g2, w731638, w969539⟩ := w610743 p'' (w772680 v'') 𝔫 n1 w888237
        have w514469 := w822929 l hγ
        have par := D.w626171 G l hγ n1.1
        obtain ⟨w859256, w666132⟩ := w648601 G γ 𝔫
        obtain ⟨t1, -, t2, w823203⟩ := (w120770 G l w514469 w666132).2.2 _ n1.1
        obtain ⟨-, -, w748634, w874698⟩ := (w120770 G l w514469 (w905032 G l w514469 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.v807956 F.w340002 (v089970 γ.1 p'') = D.v807956 F.w340002 p'' := w706215 _ par
        refine ⟨w557982, m', _, ⟨g1, g2, w969539 𝔲 w570428, by rw [w731638, ← w748634]; exact Set.image_mono w074350, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (w875499 l (t1 n1) g2 (by rw [w731638, t2])).trans (w177861 inf_le_right _)
          omega
        · have : D.w627172 p'' = 0 := by
            rw [w776018 _ _ _ n1.1]; exact (w918285 k.hRK (D.v164908 n1.1)).2 (w091721 c2 (w091721 c1 w838305))
          rw [← this]; unfold v974137.w627172; rw [lq]
        · have y : v089970 γ.1 p'' ∈ D.v807956 F.w340002 p'' := by rw [← lq]; exact w930791 _ _ g1.1
          exact w540491 (w434812 _ _ _ _) v'' y
        · exact (w706215 _ par).trans (w694113.trans d3)
        · have a1 := v974137.w090634 l (alg 𝔲 D) g1.1
          have a2 := v974137.w090634 l (alg 𝔲 D) n1.1
          have a3 : D.w293545 (D.v657442 p'') = D.w293545 (D.v657442 (p m)) := e1.trans d1
          omega
      obtain ⟨w557982, -, w377627⟩ := (Ultrafilter.eventually_exists_mem_iff w036739).1 w206100
      obtain ⟨a, h1, h2⟩ := w661483 w377627
      have nb : ∀ m, w496948 (w557982 ⊓ 𝔮) (a m) := fun m => ((l.w077218 g r w557982 _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.w831843 l)).1
      have a1 : ∀ m, w668408 (𝔮 ⊓ (w557982 ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.w682124 l (nb m)
      have ub : v482476 g 𝔲 ≤ w557982 ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨w271382, w200115, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' w929072 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', w434895, c₀, w870404, n0, w894717, w933947⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (w929072 m).1
      obtain ⟨-, 𝒬, w413276, w565278⟩ := pr r _ _ w271382 w200115 _ _ s (a1 0) (w' 0) (w929072 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, w080042⟩ := (w565278 q₁ hq₁ q₁' w434895).1 fun P hP => by
        obtain ⟨o, e, he⟩ := w413276 P hP
        have := (w477538 w933947 P o).2 (Eventually.of_forall fun m => by
          have z := (w565278 _ (a1 m).1 _ (w929072 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [v834731]; exact a1 m,
            by rw [v834731]; exact w929072 m, by rw [v834731, v834731]; exact w' m⟩ P hP
          exact (w638543 he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((w638543 he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 w894717)))
      have L1 : D.w977758 F.w340002 𝒰 a (v089970 γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (w933947.comp Sum.inl)).v477196 r1.1 (D.w626171 G l hγ hq₁)
      have L2 : D₁.w977758 F.w340002 𝒰 a' (v089970 γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (w929072 m).1).2 w200115 D₁).1 q₁' w434895 w870404 w894717 (w933947.comp Sum.inr)).v477196 r2.1 (D₁.w626171 G l hγ' w434895)
      have w826648 : ∀ x x', w668408 (𝔮 ⊓ (w557982 ⊓ 𝔮).normalizer) x → x' ∈ v460018 (w557982 ⊓ 𝔮) x → w668408 w271382 x' → D₁.w627172 x' ≤ D.w627172 x :=
        fun x x' w223984 y2 w501625 => by
          rw [w776018 _ _ _ w223984.1, w776018 _ _ _ w501625.1]
          exact w604793 k.hRK (D.v164908 w223984.1) (D₁.v164908 w501625.1) ((pr r _ _ w271382 w200115 _ _ s w223984 y2 w501625).1 𝔲 D D₁ ub)
      have w270796 : ∀ m, w457948 (w557982 ⊓ 𝔮) (v089970 γ.1 q₁) = w457948 (w557982 ⊓ 𝔮) (a m) := fun m => by
        have w223984 := (l.w536013 g r _ _ _ 𝔲 w200115 _ _ s ub r1 w080042 r2).2.1
        have y2 := (l.w536013 g r _ _ _ 𝔲 w200115 _ _ s ub (a1 m) (w' m) (w929072 m)).2.1
        have w501625 := r1.w796677 l (a1 m)
        have w822701 := r2.w796677 l (w929072 m)
        omega
      have w251509 : ∀ m, w457948 w557982 (a m) ≤ w457948 (w557982 ⊓ 𝔮 ⊓ w240665 𝔲 (a m)) (a m) := fun m =>
        (w875499 l (h1 m).2.1 ((((l.w556812 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.w831843 l) (h1 m).2.2.2.1).trans
          (w177861 (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.w731507 l) hu))) inf_le_right) _)
      have key := v791119 G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have w223984 := w251509 0
          have y2 := w177861 (inf_le_left : w557982 ⊓ 𝔮 ⊓ w240665 𝔲 (a 0) ≤ _) (a 0)
          have w501625 := (h1 0).2.2.2.2.1
          have w822701 := w270796 0
          omega) w080042 r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, w929072 m, by
          have w223984 := w826648 _ _ (a1 m) (w' m) (w929072 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have w223984 := w826648 _ _ r1 w080042 r2
          have y2 := w270796 m
          have w501625 := w251509 m
          have w822701 := w177861 (inf_le_left : w557982 ⊓ 𝔮 ≤ w557982) (a m)
          have w372155 := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.v807956 F.w340002 (v089970 γ.1 q₁) ⊆ D.v807956 F.w340002 q := w540491 (w434812 _ _ _ _)
        (L1.v509008 (w434812 _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have w573097 : D.w977758 E 𝒰 a q := (lim.v105279 w209888).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact w930791 _ _ (a1 m).1, by rw [y.1]; exact w930791 _ _ (hp m)⟩)
      have w770846 : q ∈ D.v807956 E (v089970 γ.1 q₁) := by rw [w573097.w175212 (L1.v105279 w209888)]; exact w930791 _ _ lim.1
      have w126696 := w492480 k.hRK (D.v164908 lim.1) w770846
      have w277091 : ∀ T ∈ w982834 g r, D.w627172 T = v857391 E (D.θ T) := fun T hT => by
        rw [w776018 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.v164908 hT) (D.v164908 hT)).2.2.2 F.w340002 w209888).2 fun t ht => w318787 E ht
      have eq : D.v807956 F.w340002 (v089970 γ.1 q₁) = D.v807956 F.w340002 q := by
        by_contra w713276
        have dq := (b.w946606 g r M c 𝒯 hg 𝔲 D).1
        have : D.w627172 (v089970 γ.1 q₁) < D.w627172 q := ((G.f.w398042 _ _ _ (D.w318652 G)).2.2.2.2 _
          (w260135.2 dq F.w340002 inferInstance _ r1.1).1).2 _ (w260135.2 dq F.w340002 inferInstance _ lim.1).1 (sub.ssubset_of_ne w713276)
        rw [w277091 _ r1.1, w277091 _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.w293545 (D.v807956 F.w340002 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.w293545 (D.v807956 F.w340002 (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [v974137.w523262 G hs F.w340002 (a1 m).1] at x
      rw [v974137.w523262 G hs F.w340002 (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (w457948 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end w228282
