import Mathlib
import R.M92452
import R.M94334
import R.M98547
import R.M78301
import R.M66304
import R.M83154
import R.M29553
import R.M55916
import R.M91027
import R.M49707
import R.M10244
import R.M16430
import R.M93968
import R.M20838
import R.M85715
import R.M17238
import R.M17476
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w384169 {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem w919925 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem w301707 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem w595731 {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ w304552
    rw [← w304552]
    simp

private theorem w767047 {A B : Scheme.{u}} (φ : A ⟶ B) (c : w129261 B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.v482225 i,
      ψ ≫ c.w011900 i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.v482225 i, ψ ≫ c.w011900 i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.v482225 i), u ≫ c.w011900 i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.w011900 0) := by
      rw [w129261.w019596]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.w011900 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have w930122 : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m w930122 ψ hψ
    have hbl : w718279 (c.w058096 m) (c.center m) := c.w836267 m w930122
    have w846563 : w700544 ((c.center m).comap ψ) := by
      rw [htop]
      exact w262084 _
    have h2 : c.w058096 m ≫ c.w011900 m = c.w011900 (m + 1) := by
      rw [w129261.w576399]
      exact c.w258410 _
    refine ⟨hbl.lift ψ w846563, ?_, ?_⟩
    · have h1 : hbl.lift ψ w846563 ≫ c.w058096 m = ψ := hbl.v687630 ψ w846563
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have w127870 : u ≫ c.w058096 m = v ≫ ψ := by
        refine hu T v (u ≫ c.w058096 m) ?_
        rw [Category.assoc, h2]
        exact h
      have w089442 : w700544 ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact w638898 v
      refine hbl.v849161 w089442 w127870 ?_
      rw [Category.assoc, hbl.v687630 ψ w846563]

private theorem w288479 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : w129261 X'}
    {t : w129261 X} (c : w648944 φ t' t)
    (K : ∀ i : ℕ, (t.v482225 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.v482225 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = w138317 (t.w058096 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (w779270 : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.v482225 j).IdealSheafData)
    (h : L = (K i).comap (c.w713498 j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.w713498 j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.w315665 j hj)
  have : AlgebraicGeometry.IsNoetherian (t.v482225 (i + 1)) := hN (i + 1) hilt
  have w221870 : ((t.center i).comap (t.w058096 i)).comap (c.w713498 j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.w515966 j hj i hi]
    exact c.w289798 j hj i hi w779270
  rw [h, hrec i hilt,
    w947660.w709069 (t.w058096 i) (t.center i) (K i)
      (c.w713498 j hj (i + 1) hi) w221870,
    ← Scheme.IdealSheafData.comap_comp, ← c.w515966 j hj i hi]

private theorem w416997 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : w129261 X'}
    {t : w129261 X} (c : w648944 φ t' t)
    (K : ∀ i : ℕ, (t.v482225 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.v482225 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = w138317 (t.w058096 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.v482225 j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (w779270 : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.w713498 j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.w713498 j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have w964017 : p < c.idx j := hi
    exact w288479 c K hN hrec j hj p w964017 (w779270 p hp w964017) L (ih (le_of_lt w964017))

private theorem w574068 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : w129261 X'}
    {t : w129261 X} (c : w648944 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.v482225 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.v482225 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.v482225 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.v482225 j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = w138317 (t.w058096 i) (t.center i) (K i))
    (w078054 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = w138317 (t'.w058096 j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have w578226 : c.idx j < t.length := c.w385908 j hj
  have : AlgebraicGeometry.IsNoetherian (t.v482225 (c.idx j + 1)) := hN (c.idx j + 1) w578226
  have : AlgebraicGeometry.IsNoetherian (t'.v482225 (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.w933898 j (le_of_lt hj)
  have hsq := c.w309828 j hj
  have key := w947660.w711354
    (t.w058096 (c.idx j)) (c.map j (le_of_lt hj)) (t'.w058096 j)
    (c.w713498 (j + 1) hj (c.idx j + 1) (c.w521986 j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.w836267 (c.idx j) w578226)
  have e1 : K (c.idx j + 1)
      = w138317 (t.w058096 (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) w578226
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.w713498 (j + 1) hj (c.idx j + 1) (c.w521986 j hj)) := by
    rw [w078054 j hj, e1, key, h, c.w056331 j hj]
  have w779270 : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.w948520 j hj i h1 h2
  have hfin := w416997 c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.w521986 j hj) w779270 e2 (c.idx (j + 1)) (c.w521986 j hj) le_rfl
  rw [c.w286009 (j + 1) hj] at hfin
  exact hfin

private theorem w493159 {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : w129261 X'}
    {t : w129261 X} (c : w648944 φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.v482225 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.v482225 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.v482225 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.v482225 j))
    (w579418 : K' 0 = (K 0).comap (c.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = w138317 (t.w058096 i) (t.center i) (K i))
    (w078054 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = w138317 (t'.w058096 j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.v387898 := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have w779270 : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.w498096 i h2
      have hfin := w416997 c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) w779270 w579418
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.w286009 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact w574068 c K K' hN hN' hrec w078054 m hj (ih (Nat.le_of_lt hj))
  have w890221 := main t'.length le_rfl
  have w343997 : c.v387898 = c.map t'.length le_rfl ≫ eqToHom (congrArg t.v482225 c.w042116) := rfl
  rw [w890221, w343997, Scheme.IdealSheafData.comap_comp, w384169]
  exact c.w042116

namespace w648944

section w268116

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem w951313 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  w919925 (c.isPullback j hj)

theorem w005428 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.v387898 :=
  w919925 c.w387715

theorem w501749 {s' : w129261 X'} {s : w129261 X} (c : w648944 φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.v387898 :=
  w301707 c.w387715

end w268116

section w494574

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev w888362 {S : w570236 p I m E} {S' : w570236 q I' m E'}
    (c : w648944 g S'.tow129261 S.tow129261)
    (K : ∀ i : ℕ, (S.v482225 i).IdealSheafData) (K' : ∀ j : ℕ, (S'.v482225 j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.w713498 j hj i hi)

theorem w563935 {s : w519411 p I m E} {s' : w519411 q I' m E'}
    (d : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (w579418 : K' 0 = (K 0).comap (d.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = w138317 (s.map i) (s.center i) (K i))
    (w078054 : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = w138317 (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.v387898 := by
  refine w493159 d K K' ?_ ?_ w579418 ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [w519411.w717568, w519411.w502449]
    exact hrec i hi
  · intro j hj
    rw [w519411.w717568, w519411.w502449]
    exact w078054 j hj

end w494574

end w648944

theorem w285850 {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : w129261 A) (c : w129261 B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.v482225 i,
      ψ ≫ c.w011900 i = φ → (c.center i).comap ψ = ⊤) :
    w543961 φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := w767047 φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine w648944.w030392
    { idx := fun _ => c.length
      map := fun j _ => n.w011900 j ≫ ψ
      w042116 := rfl
      w385908 := fun j hj => absurd hj (hlt j)
      w521986 := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      w056331 := fun j hj => absurd hj (hlt j)
      w263337 := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.w011900 0) := by
      rw [w129261.w019596]
      infer_instance
    exact w595731 (n.w011900 0) ψ (c.w011900 c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨w008255, w366857, w135280⟩ := w767047 φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap w008255 = ⊤ := hinv i hi w008255 w366857
    obtain ⟨w, hw1, w503105⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.w011900 i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.w011900 i) φ
        = Limits.pullback.snd (c.w011900 i) φ ≫ w008255 :=
      w135280 _ (Limits.pullback.snd (c.w011900 i) φ) (Limits.pullback.fst (c.w011900 i) φ)
        Limits.pullback.condition
    have hza : w008255.base ((Limits.pullback.snd (c.w011900 i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.w011900 i) φ ≫ w008255).base w
        = (Limits.pullback.fst (c.w011900 i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ w900427 ((c.center i).comap w008255)
        ((Limits.pullback.snd (c.w011900 i) φ).base w) := by
      refine le_trans ?_ (w924105 w008255 (c.center i) _)
      show (1 : ℕ∞) ≤ w900427 (c.center i) (w008255.base _)
      rw [hza]
      exact (w723165 _ _).2 hz
    rw [htop, w915864] at key
    simp at key

namespace w302673

theorem w699870 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : w519411 p I m E) (s' : w519411 q I' m E')
    (d : w648944 g s'.w134221.tow129261 s.w134221.tow129261)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (w579418 : w664967 s' (H.comap g) 0 =
      (w664967 s H 0).comap (d.w713498 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      w664967 s H (i + 1) =
        w138317 (s.map i) (s.center i) (w664967 s H i))
    (w078054 : ∀ j : ℕ, j < s'.length →
      w664967 s' (H.comap g) (j + 1) =
        w138317 (s'.map j) (s'.center j) (w664967 s' (H.comap g) j))
    (htop : w850510 s H = w664967 s H s.length)
    (w578022 : w850510 s' (H.comap g) = w664967 s' (H.comap g) s'.length) :
    w850510 s' (H.comap g) = (w850510 s H).comap d.v387898 := by
  rw [htop, w578022]
  exact w648944.w563935 d (w664967 s H)
    (w664967 s' (H.comap g)) hN hN' w579418 hrec w078054

end w302673

end w947660
