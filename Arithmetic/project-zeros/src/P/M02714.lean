module
public import P.M85227

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961

def w787312 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) : v257026 v642603 := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (v642603.v163401 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem w364152 (ω : v257026 v642603) {n n' : v642603} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem w535641 (m : v642603) : Nat.unpair (v642603.v602423 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem w918806 {n : v642603} (h : (Nat.unpair n.2).1 = 0) : v642603.v602423 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem w424120 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) : v642603.v163401 0 (w787312 g ω) = g (v642603.v163401 0 ω) := by
  funext m
  apply Fin.ext
  show ((w787312 g ω (v642603.v602423 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (v642603.v602423 0 m).2).1 = 0 := by rw [w535641]
  unfold w787312
  rw [if_pos h0]
  exact w364152 _ (by rw [w535641]; rfl)

theorem w325524 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) {n : v642603} (h : (Nat.unpair n.2).1 ≠ 0) :
    w787312 g ω n = ω n := by
  unfold w787312
  rw [if_neg h]

theorem w887926 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) {n : v642603} (h : (Nat.unpair n.2).1 = 0) :
    (w787312 g ω n : ℕ) = (g (v642603.v163401 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((v642603.v163401 0 (w787312 g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (v642603.v163401 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [w424120]
  rw [← this]
  exact w364152 _ (w918806 h).symm

theorem w243863 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) (hg : g (v642603.v163401 0 ω) = v642603.v163401 0 ω) :
    w787312 g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [w887926 g ω h, hg]
    exact w364152 _ (w918806 h)
  · exact w325524 g ω h

theorem w835469 (g g' : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) :
    w787312 g (w787312 g' ω) = w787312 (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [w887926 _ _ h, w887926 _ _ h, w424120]
    rfl
  · rw [w325524 _ _ h, w325524 _ _ h, w325524 _ _ h]

theorem w741378 {J : Finset v642603} {a b : v257026 v642603} : (v187697 J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : v257026 v642603) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : v257026 v642603) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem w947243 {J : Finset v642603} {a b : v257026 v642603} : (w253013 J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : v257026 v642603) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : v257026 v642603) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem w894898 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) : w787312 g⁻¹ (w787312 g ω) = ω := by
  rw [w835469]
  apply w243863
  rw [inv_mul_cancel]
  rfl

theorem w063208 (g : Equiv.Perm (v257026 v642603)) (ω : v257026 v642603) : w787312 g (w787312 g⁻¹ ω) = ω := by
  rw [w835469]
  apply w243863
  rw [mul_inv_cancel]
  rfl

def w188615 (g : Equiv.Perm (v257026 v642603)) : Equiv.Perm (v257026 v642603) :=
  ⟨w787312 g, w787312 g⁻¹, w894898 g, w063208 g⟩

theorem w752915 : w188615 1 = 1 := by
  ext ω n
  exact congrArg (fun x : v257026 v642603 => (x n : ℕ)) (w243863 1 ω rfl)

theorem w628030 (g g' : Equiv.Perm (v257026 v642603)) : w188615 (g * g') = w188615 g * w188615 g' := by
  ext ω n
  show (w787312 (g * g') ω n : ℕ) = (w787312 g (w787312 g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [w887926 _ _ h, w887926 _ _ h, w424120]
    rfl
  · rw [w325524 _ _ h, w325524 _ _ h, w325524 _ _ h]

theorem w332752 {g : Equiv.Perm (v257026 v642603)} {I : Finset v642603} (hg : Renaming g I) :
    Renaming (w188615 g) (I.image (v642603.v602423 0)) := by
  refine ⟨fun ω => w741378.2 fun n hn => ?_, fun ω ω' hω => w947243.2 fun n hn => ?_⟩
  · show w787312 g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, w918806 h⟩)
      apply Fin.ext
      rw [w887926 g ω h, w741378.1 (hg.1 (v642603.v163401 0 ω)) _ hm]
      exact w364152 _ (w918806 h)
    · exact w325524 g ω h
  · show w787312 g ω n = w787312 g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (v642603.v602423 0 m).2).1 = 0 := by rw [w535641]
    have hres : (w253013 I) (v642603.v163401 0 ω) (v642603.v163401 0 ω') :=
      w947243.2 fun m' hm' => w947243.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := w947243.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [w887926 g ω h0, w887926 g ω' h0]
    have hmm : ((v642603.v602423 0 m).1, (Nat.unpair (v642603.v602423 0 m).2).2) = m := by rw [w535641]; rfl
    rw [w364152 _ hmm, w364152 _ hmm, hgm m hm]

theorem w599084 (g : w354531 v642603) : w663204 (w188615 g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, w332752 hI⟩

def v602423 : w354531 v642603 →* w354531 v642603 where
  toFun g := ⟨w188615 g.1, w599084 g⟩
  map_one' := Subtype.ext w752915
  map_mul' g g' := Subtype.ext (w628030 g.1 g'.1)

theorem w726550 (g : w354531 v642603) (ω : v257026 v642603) (m : v642603) :
    ((v602423 g).1 ω (v642603.v602423 0 m) : ℕ) = (g.1 (v642603.v163401 0 ω) m : ℕ) := by
  have := congrArg (fun x : v257026 v642603 => (x m : ℕ)) (w424120 g.1 ω)
  exact this

theorem w141415 (g : w354531 v642603) (ω : v257026 v642603) {n : v642603} (hn : ∀ m, v642603.v602423 0 m ≠ n) :
    (v602423 g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (w918806 h)
  exact w325524 g.1 ω h

theorem w617525 {I : Finset v642603} {g : w354531 v642603} (hg : Renaming g.1 I) (σ : Equiv.Perm v642603) (s : w354531 v642603)
    (hs : ∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = v642603.v602423 0 n) :
    s * g * s⁻¹ = v602423 g := by
  have hsi : ∀ (ω : v257026 v642603) (n : v642603), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (w787312 g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : v642603.v602423 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, w535641]
    have w365556 : (w253013 I) (s.1⁻¹ ω) (v642603.v163401 0 ω) := w947243.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := w947243.1 (hg.2 _ _ w365556) _ hI
    rw [hg', w887926 g.1 ω h0]
    exact w364152 _ (v642603.w613597 (hn.trans (w918806 h0).symm)).2
  ·
    rw [w741378.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, w918806 h0])
        rw [this]; exact hm
      rw [w887926 g.1 ω h0, w741378.1 (hg.1 (v642603.v163401 0 ω)) _ hm]
      exact w364152 _ (w918806 h0).symm
    · rw [w325524 g.1 ω h0]

def w518530 (I : Finset v642603) : Prop := ∀ n ∈ I, ∀ m, v642603.v602423 0 m ≠ n

end w920300.w196431
