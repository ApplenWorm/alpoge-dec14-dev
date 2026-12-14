module

public import P.M94311

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w560388.w079682
open w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K}

section w206673
variable {e f g : v879065 M} {A B : M.Sub Unit}

theorem w544785 (he : e * e = e) (h : A ≤ v825352 e) : A.v945542 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((v747052.Sub.w275936 he).1 (h hx))
  exact le_antisymm (v747052.Sub.w457725.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem w794135 : A ≤ v747052.Sub.w884235 f ⊥ ↔ A.v945542 f = ⊥ := by
  rw [← le_bot_iff]
  exact ((v747052.Sub.w702029 f) A ⊥).symm

theorem w685047 (f : v879065 M) (A B : M.Sub Unit) :
    w919496.rel (L := M.Sub Unit) (A.v945542 f) (B.v945542 f) ≤ w919496.rel A B := by
  rw [w919496.w759258, w919496.w759258, ← v747052.Sub.w772535]
  exact w322504.w454661 f le_sup_right

theorem w902777 (f : v879065 M) (A B : M.Sub Unit) :
    w919496.v560712 (L := M.Sub Unit) (A.v945542 f) (B.v945542 f) ≤ w919496.v560712 A B := by
  rw [w919496.w189959, w919496.w189959]
  exact add_le_add (w685047 f A B) (w685047 f B A)

theorem w387477 (A B : M.Sub Unit) : w919496.rel A B ≤ w919496.v560712 A B := by
  rw [w919496.w189959]
  exact le_add_of_nonneg_right (w919496.w858848 B A)

theorem w721502 (h : B.v945542 g = ⊥) (A : M.Sub Unit) : w322504.w553964 (M := M) (A.v945542 g) ≤ w919496.rel A B := by
  have ker := w322504.w168669 (inf_le_inf_left A (w794135.2 h))
  rw [w919496.rel, w322504.w230914, w322504.w230914]
  linarith [w322504.w193360 g A]

theorem w788968 (he : e * e = e) (f : v879065 M) :
    w322504.v857391 (f - e) ≤ w919496.rel (v825352 f) (v825352 e) + w919496.rel (v825352 (1 - f)) (v825352 (1 - e)) := by
  have w681963 : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (w322504.w776086 _ _).trans (add_le_add ?_ ?_)
  · rw [← w832570, w613999]
    exact w721502 (by rw [← w613999, w681963.one_sub_mul_self, w305339]) _
  · rw [w322504.w561639, ← w832570, w613999]
    exact w721502 (by rw [← w613999, w681963.mul_one_sub_self, w305339]) _

theorem w744529 (f g h : v879065 M) : w322504.v857391 (f - h) ≤ w322504.v857391 (f - g) + w322504.v857391 (g - h) := by
  simpa only [sub_add_sub_cancel] using w322504.w776086 (f - g) (g - h)

theorem w828040 (f g : v879065 M) : w322504.v857391 (f - g) = w322504.v857391 (g - f) := by rw [← neg_sub, w322504.w561639]

theorem w146814 (c : K) (f : v879065 M) : w322504.v857391 (c • f) ≤ w322504.v857391 f :=
  w322504.w168669 (v747052.Sub.w245241 c f ⊤)
end w206673

variable (G : w067741 M) {φ ψ : v879065 M} {S T : M.Sub Unit}

def w403186 (φ : v879065 M) : v879065 M := (G.v378646 fun i => G.π i * φ).choose

theorem w936964 (φ : v879065 M) (i : ℤ) : w403186 G φ * G.π i = G.π i * φ * G.π i :=
  (G.v378646 fun i => G.π i * φ).choose_spec i

theorem w116906 : w403186 G 1 = 1 := G.w061948 fun i => by rw [w936964, mul_one, G.idem, one_mul]

theorem w888148 : w403186 G 0 = 0 := G.w061948 fun i => by simp [w936964]

theorem w173500 (φ ψ : v879065 M) : w403186 G (φ + ψ) = w403186 G φ + w403186 G ψ := G.w061948 fun i => by
  simp only [w936964, add_mul, mul_add]

theorem w940004 (φ ψ : v879065 M) : w403186 G (φ - ψ) = w403186 G φ - w403186 G ψ := G.w061948 fun i => by
  simp only [w936964, sub_mul, mul_sub]

theorem w919274 (c : K) (φ : v879065 M) : w403186 G (c • φ) = c • w403186 G φ := G.w061948 fun i => by
  simp only [w936964, smul_mul_assoc, mul_smul_comm]

theorem w187483 (i : ℤ) : G.π i * G.v780494 (Set.Ici (i + 1)) = 0 := G.w061948 fun j => by
  rw [mul_assoc, G.w936783, zero_mul]
  split_ifs with h
  exacts [G.w775305 i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem w396931 {i : ℤ} (h : Stab φ (G.v494659 i)) :
    G.v780494 (Set.Ici i) * (φ * G.v780494 (Set.Ici i)) = φ * G.v780494 (Set.Ici i) := by
  rw [← w210015 (G.w020030 _), w613999, ← G.w390620]
  exact h

variable {G} in
theorem w038812 (h : ∀ i, Stab φ (G.v494659 i)) (i : ℤ) : G.π i * φ * G.v780494 (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.v780494 (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← w396931 (h (i + 1)), ← mul_assoc, w187483, zero_mul]
  rw [← sub_zero (G.π i * φ * G.v780494 (Set.Ici i)), ← zero, ← mul_sub, G.w537022]

variable {G} in
theorem w610656 (h : ∀ i, Stab φ (G.v494659 i)) (h' : ∀ i, Stab ψ (G.v494659 i)) :
    w403186 G (φ * ψ) = w403186 G φ * w403186 G ψ := G.w061948 fun i => by
  have up : G.v780494 (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← w210015 (G.w020030 _), w613999, ← G.w390620]
    exact (v747052.Sub.w316784 ψ (G.w773080 le_rfl)).trans (h' i)
  calc w403186 G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [w936964, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← w038812       h, mul_assoc _ (G.v780494 _), up]
    _ = w403186 G φ * w403186 G ψ * G.π i := by rw [mul_assoc (w403186 G φ), w936964, ← w936964]; simp only [mul_assoc]

def w189907 (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.v494659 i).v945542 (G.π i)
def w552988 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, w189907 G S i

theorem w883122 (h : S ≤ T) : w552988 G S ≤ w552988 G T :=
  iSup_mono fun _ => v747052.Sub.w316784 _ (inf_le_inf_right _ h)

theorem w376058 (S : M.Sub Unit) (i : ℤ) : w189907 G S i ≤ v825352 (G.π i) := w291878 _ _

theorem w235364 (i : ℤ) : G.v494659 i ⊓ v747052.Sub.w884235 (G.π i) ⊥ = G.v494659 (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.w474072 (by omega)) (w794135.2 ?_))
  · set A := G.v494659 i ⊓ v747052.Sub.w884235 (G.π i) ⊥
    have fix : A.v945542 (G.v780494 (Set.Ici i)) = A := w544785 (G.w020030 _) (inf_le_left.trans (G.w390620 i).le)
    rw [← fix, eq_add_of_sub_eq (G.w537022 i), G.w390620 (i + 1)]
    refine (v747052.Sub.w588601 _ _ A).trans (sup_le ?_ (w291878 _ _))
    exact (w794135.1 inf_le_right).trans_le bot_le
  · rw [G.w390620, ← w613999, w187483, w305339]

theorem w299117 (S : M.Sub Unit) (i : ℤ) :
    w322504.w553964 (w189907 G S i) = w322504.w553964 (S ⊓ G.v494659 i) - w322504.w553964 (S ⊓ G.v494659 (i + 1)) := by
  rw [w322504.w193360 (G.π i) (S ⊓ G.v494659 i), inf_assoc, w235364, add_sub_cancel_right, w189907]

theorem w568264 (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    w322504.w553964 (⨆ i ∈ Set.Ico a b, w189907 G S i) = w322504.w553964 (S ⊓ G.v494659 a) - w322504.w553964 (S ⊓ G.v494659 b) := by
  induction b, h using Int.leInduction with
  | base => simp [w322504.w629957]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have w821279 : w189907 G S b ⊓ ⨆ i ∈ Set.Ico a b, w189907 G S i = ⊥ :=
      ((G.v538817 b).disjoint.mono ((w376058 G S b).trans (G.w773080 le_rfl))
        (iSup₂_le fun i hi => (w376058 G S i).trans (G.w746417 hi.2))).eq_bot
    have add := w322504.w863387 (w189907 G S b) (⨆ i ∈ Set.Ico a b, w189907 G S i)
    rw [w821279, w322504.w629957, add_zero, ih, w299117] at add
    rw [ins, iSup_insert, add]
    ring

theorem w306747 (S : M.Sub Unit) : w322504.w553964 (w552988 G S) = w322504.w553964 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, w189907 G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, w189907 G S i = w552988 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := w694147.w446637 mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.v494659 i := fun _ _ h => inf_le_inf_left S (G.w474072 h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.v494659 (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.v494659 (-n) := fun _ _ h => G.w474072 (by omega)
    have top : ⨆ n : ℕ, G.v494659 (-n) = ⊤ := top_le_iff.1 (G.w660976.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.w474072 (by omega))))
    have := w694147.w446637 (a := fun n : ℕ => S ⊓ G.v494659 (-n)) fun _ _ h => anti (by omega)
    rwa [← w694147.w140345 mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.v494659 n)) atTop (𝓝 0) := by
    have := w694147.w630051 anti
    rw [← inf_iInf, G.w914411, inf_bot_eq, w694147.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, w322504.w230914, ← w568264 G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem w835283 (h : ∀ i, Stab (G.π i) S) : w552988 G S = S :=
  w322504.w481802 (iSup_le fun i => (v747052.Sub.w316784 _ inf_le_left).trans (h i)) (w306747 G S).ge

theorem w588416 : w552988 G ⊤ = ⊤ := w835283 fun _ => le_top

variable {G} in
theorem w043363 (h : ∀ i, Stab φ (G.v494659 i)) (S : M.Sub Unit) :
    (w552988 G S).v945542 (w403186 G φ) ≤ w552988 G (S.v945542 φ) := by
  rw [w552988, w322504.w989222]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.v494659 i).v945542 (G.v780494 (Set.Ici i)) = S ⊓ G.v494659 i :=
    w544785 (G.w020030 _) (inf_le_right.trans (G.w390620 i).le)
  rw [w189907, ← v747052.Sub.w135733, w936964, ← w038812 h, v747052.Sub.w135733, fix, v747052.Sub.w135733]
  exact v747052.Sub.w316784 _ (le_inf (v747052.Sub.w316784 φ inf_le_left)
    ((v747052.Sub.w316784 φ inf_le_right).trans (h i)))

variable {G} in
theorem w716544 (h : ∀ i, Stab φ (G.v494659 i)) : v825352 (w403186 G φ) ≤ w552988 G (v825352 φ) := by
  simpa only [w588416, v825352] using w043363 h ⊤

variable {G} in
theorem w340235 (h : ∀ i, Stab φ (G.v494659 i)) : w322504.v857391 (w403186 G φ) ≤ w322504.v857391 φ :=
  (w322504.w168669 (w716544 h)).trans_eq (w306747 G _)

variable {G} in
theorem w510641 {u : (v879065 M)ˣ} (h : ∀ i, Stab u.1 (G.v494659 i)) (h' : ∀ i, Stab u⁻¹.1 (G.v494659 i))
    (S : M.Sub Unit) : (w552988 G S).v945542 (w403186 G u.1) = w552988 G (S.v945542 u.1) := by
  let v : (v879065 M)ˣ := ⟨w403186 G u.1, w403186 G u⁻¹.1, by rw [← w610656 h h', Units.mul_inv, w116906],
    by rw [← w610656 h' h, Units.inv_mul, w116906]⟩
  refine w322504.w481802 (w043363 h S) ?_
  rw [w306747, w221558 u, ← w306747 G S]
  exact (w221558 v _).ge

end w357961.w560388.w079682
