module
public import P.M60167
public import P.M46431
public import P.M99186
public import P.M17582

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

def w859950 : Prop :=
  w906586 → w252866 → w009592 → w891226 →
    w455215 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), w980309 k → w755114 m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → w532281 g M

def w509552 : Prop :=
  w252866 → w680413 → w285509 →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → w532281 g M) →
      w696750 g 2 K₂ → w277538 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → w100988 g M

def w781334 : Prop :=
  w680413 → w285509 →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → w532281 g M) →
      w302767 g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → w686321 g M

def w599278 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (w925012 B B' w064963 w881715 w856118 w387013 : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * w716223 (w100754 w925012 B B') (w298266 k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * w881715 g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * w064963 g)) * w100754 w925012 B B' g * w856118 g * w387013 g

theorem w996943
    (w271756 : w859950) (w177180 : w509552)
    (w669104 : w781334) (w424912 : w317082)
    (w929495 : w161438) (w046028 : w001394)
    (w529359 : w503891) (w477718 : w858458)
    (w922290 : w740542) (w759275 : w505388)
    (w259069 : w062583) (w468923 : w244711)
    (w701522 : w326411) (w470053 : w757306)
    (w975562 : w023524) (w621813 : w045610)
    (w858019 : w010445) (w397953 : w442564)
    (w568976 : w534721) (w331417 : w123585)
    (w958121 : w899470)
    (hBD : w235184) (w280628 : w891226) (w409370 : w009592)
    (w357609 : w252866) (w951788 : w397741)
    {k : ℕ → ℕ} (hk : w980309 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : w755114 m) {w925012 : ℕ → ℕ}
    (w620509 : ∀ g, 0 < w925012 g ∧ ∀ M : ℕ, 0 < M → w925012 g ∣ M → w679792 g M)
    {c : ℕ → ℝ} (hc : w486979 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → w351830 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → w366504 g (c g) M) {w064963 : ℕ → ℕ}
    (w430520 : ∀ g, 0 < w064963 g ∧ w302767 g 2 (w064963 g)) {w881715 : ℕ → ℕ}
    (hKs : ∀ g, 0 < w881715 g ∧ w277538 g (w881715 g)) {w856118 : ℕ → ℕ}
    (w270582 : ∀ g, 0 < w856118 g ∧ ∀ M : ℕ, 0 < M → w856118 g ∣ M → w062723 g M)
    {w387013 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (w162880 : w205661 w387013 D) :
    w408296 (w599278 k m w925012 B B' w064963 w881715 w856118 w387013) D := by
  have hχ : w446931 := w105417
  have w768197 : w963707 := w339409
  have hprime : w036464 := w114409 w459582
  have w450238 : w821816 := w379061 w459582
    w925158 w951788 w768197
  have w638264 : w680413 := w321363 w280628 w357609
  have w221389 : w285509 := w040287 w357609
  have w133356 : w417626 := w999776
    w250189 w357609 w280628 w925158
    w606140
  have hJ2 : w455215 :=
    w178087 w925158 w357609 w133356
  have hU : ∀ g : ℕ, w574196 g :=
    w135314 w342018
  have w249456 := w759275 w046028 w529359 w477718 (w728637 hBD) w925012 B B' c w620509 hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have w789555 : w584600 (w298266 k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      w929495 w227491 w357609 w409370 w280628 hJ2 w221389 k m (fun _ N => 2 * N) hk hm
        w424912 g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := w259069 w922290 hprime w450238 w357609 _ _ w249456 w789555
  have w168006 : ∀ (g M : ℕ) (hM : 0 < M), w818856 g M hM := fun g M hM =>
    w286071 g M hM
      (w726646 g M hM (w795088 (g := g) (M := M))
        (w902860 g M) (hU g) (w925190 g M hM))
  intro g
  have w055743 : 0 < w100754 w925012 B B' g := by
    unfold w100754; have := (w620509 g).1; positivity
  have hs0 : 0 < w298266 k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < w716223 (w100754 w925012 B B') (w298266 k m fun _ N => 2 * N) g := by
    unfold w716223; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos w055743 hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold w599278
    have := hm0 g; have := (w430520 g).1; have := (hKs g).1; have := (w270582 g).1; have := (w162880 g).1
    positivity
  set w859874 := w716223 (w100754 w925012 B B') (w298266 k m fun _ N => 2 * N) g
  set w084172 := w100754 w925012 B B' g with w316864
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * w881715 g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * w064963 g)
  have hd' : 4 * w859874 * Z * W * P * w084172 * w856118 g * w387013 g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨w859874 * Z * W * P * w084172 * w856118 g * w387013 g, by ring⟩ hd'
  have hLc : w859874 ∣ M := dvd_trans ⟨4 * Z * W * P * w084172 * w856118 g * w387013 g, by ring⟩ hd'
  have w512847 : Z ∣ M := dvd_trans ⟨4 * w859874 * W * P * w084172 * w856118 g * w387013 g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * w859874 * Z * P * w084172 * w856118 g * w387013 g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * w859874 * Z * W * w084172 * w856118 g * w387013 g, by ring⟩ hd'
  have w836084 : w084172 ∣ M := dvd_trans ⟨4 * w859874 * Z * W * P * w856118 g * w387013 g, by ring⟩ hd'
  have w698080 : w856118 g ∣ M := dvd_trans ⟨4 * w859874 * Z * W * P * w084172 * w387013 g, by ring⟩ hd'
  have w489203 : w387013 g ∣ M := dvd_trans ⟨4 * w859874 * Z * W * P * w084172 * w856118 g, by ring⟩ hd'
  have w565390 : w925012 g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [w316864]; unfold w100754; ring⟩ w836084
  have w468737 : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * w064963 g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have w541074 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → w532281 g M' :=
    w271756 w227491 w357609 w409370 w280628 hJ2 k m hk hm g
  have w764195 : w696750 g 2 4 := fun M' h0 h1 h2 =>
    (w424912 g 2 le_rfl).2 M' h0 h1 h2
  have w316654 : w679792 g M := (w620509 g).2 M hM w565390
  have w004750 : w028479 g M :=
    w046028 w998996 w317927 w049857
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM w512847
  have w971729 : w406385 g M := (w249456 g).2 M hM w836084
  have w543951 : w100988 g M :=
    w177180 w357609 w638264 w221389 g (m g 2 (k g)) 4 (w881715 g) w541074 w764195 (hKs g).2 M hM hW
  have w445363 : w686321 g M :=
    w669104 w638264 w221389 g (m g 2 (k g)) (w064963 g) w541074 (w430520 g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : w997356 g M :=
    w397953 w476435 w877001 w357609 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 w468737
  have w752278 : w100777 g M :=
    w858019 w476435 g M hM hbdd w445363
  have hwc : w542819 g M :=
    w331417 w049857 g M hM w543951 w971729 w752278
  have w556729 : w780766 g M := w975562 w049857 g M hM w316654 w004750
  have hcov : w023332 g M := w621813 hχ g M hM h4 w971729 w752278
  have hgp : w145131 g M := w470053 hχ w225577
    (w717202 w300926
      w444611 w721722 w428374
      w507717
      (w629398 w003567
        (w035580 w599598
          w211210))
      w541576 w516196) g M hM h4 w556729 hcov
  obtain ⟨hD0, hden⟩ := (w162880 g).2 M hM w489203
  have w459849 : w610492 g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have w600913 : w961956 g M :=
    w568976 (w697893
        (w272720 w036126))
      w183793 w225577 w626970
      w459582 w122713 hχ g M hM h4 w459849 w543951 hwc hgp
  have w313433 : w219415 g M :=
    w468923 (fun g M => w522163
      (w795088 (g := g) (M := M)) (w902860 g M) (hU g))
      g M hM w600913
  have w581550 : w762149 g M hM :=
    w701522 w168006 (w704879 w992827)
      (w258728
        (w999096 w459582 w578327)
        w779077 w459582)
      (w156607 w450238) w626970 w654403
      w447517 w379301 hχ g M hM h4 w313433 ((w270582 g).2 M hM w698080) w004750
  have w751357 : w100302 g M hM (D g M) :=
    w481476 w711548 w862285
      w608528 w859112 w573225 w474628
      w770243 hχ g M hM (D g M) h4 (w958121 g M (D g M) hD0 hden)
  exact ⟨hD0, w553001 w447517 w691043
    w230246 w942842 g M hM (D g M)
    (w918312 w447517 w379301 g M hM
      ((hconj g).2 M hM hLc)) w581550 w751357⟩

theorem w856495 {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : w408296 L N) : w785406 := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end w439130.w611278.w960567
