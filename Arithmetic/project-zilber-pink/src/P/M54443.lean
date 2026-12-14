import P.M44329
import P.M38803
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : w295602 n R}
theorem w646749 (s : List (Fin n)) : F H s (0 : w295602 n R) = 1 := by simp [F, v757584]
theorem w353338 {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ v836415 S ν k) : v ∉ v836415 S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem w648468 (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, v757584, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem w945853 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : w295602 n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => w124579 _ h i _)
variable (A) in
structure w380327 (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem v762676 (A : Subring R) : ∃ ρ, w380327 A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : w161820 H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ v836415 Λ ν 0)
include γ nd hs
theorem v387518 (hy : ∀ i, i ∉ s → y i = 0) (w333658 : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ v836415 Λ ν k → z i = 0) : ∀ i, H.wt i ∉ v836415 Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have w942729 : ∀ y : w295602 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, w819044]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ v836415 Λ ν k → y i = 0) → (∀ i, H.wt i ∉ v836415 Λ ν k → z i = 0) → ∀ i, H.wt i ∉ v836415 Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.w563512 (v674825 Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.w563512 (v674825 Λ) h1 0 q
      rw [zero_add, w646749] at d2 d3
      rw [w942729 y hy, e] at d1
      rw [w942729 z w333658] at d3
      have w485701 := w502688 (w159407 (v674825 Λ) (γ.w040839 (v674825 Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.v928440 (y := y - z) (by rw [w550753]; convert sub_mem (add_mem w485701 d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (w353338 t)) i r).trans (hz i r)) hz
theorem w580256 (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ w938593 H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.w040839 (v674825 Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ v836415 Λ μ 0, ∀ w ∈ v836415 Λ μ 0, v + w ∈ v836415 Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨w747348, w583709⟩, -⟩ := γ.v233583 (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ v836415 Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((w340474 γ).1 hg).2 c d)⟩
  rw [w648468 _ fun j _ c => w747348 j fun d => by simp [((m j).1 d).2] at c] at w583709
  rw [(γ.v233583 (v674825 Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => w747348 j fun d => c ((m j).1 d).1, w583709⟩]
  exact w747348 i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : w380327 A ρ)
include σ
theorem w249322 (hg : g ∈ w938593 H Λ ⊤ ν) : ∃ a : w295602 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ w938593 H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : w295602 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ v836415 Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ w938593 H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.v233583 (v674825 Λ) nd hs ((w340474 γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨w747348, w583709⟩, -⟩ := γ.v233583 (v674825 Λ) nd hs (mul_mem (γ.w040839 (v674825 Λ) h1 a).1 (γ.w040839 (v674825 Λ) h1 fun i => ρ (a i) - a i).1)
      have := v387518 γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, w747348 i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, w583709]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, w747348, fun i r => ?_, _, mul_mem v1 (w255173 (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        w747137 (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← w583709, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem w779880 (γ' : w161820 H A) (a1 : ∀ i, i ∉ s → a i = 0) (w747348 : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (w583709 : ∀ i, ρ (b i) = b i)
    (h : w007812 H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, w780697⟩ := γ.w040839 (v674825 Λ) h1 a
  have p := mul_mem u1 (γ.w040839 (v674825 Λ) h1 b).1
  rw [e, ← mul_assoc, w780697, one_mul] at p
  obtain ⟨z, w617143, w020316, rfl⟩ := w616895 γ' nd hs (w935453 γ γ' ((w340474 γ).2 p) (w740360 γ'.two v1))
  have : ∀ k i, H.wt i ∉ v836415 Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => w020316 i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := v387518 γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, w747348 i r]) w020316 (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← w583709, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact w617143 i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, w646749, mul_one] at e
  exact (γ.v233583 (v674825 Λ) nd hs (γ.w040839 (v674825 Λ) h1 b).1).unique ⟨w747348, rfl⟩ ⟨a1, e⟩
end
theorem w927716 (γ : w161820 H R) (ν) (hg : g ∈ w938593 H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ v836415 Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ v836415 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := w566256 (H := H) {v | v ∈ v836415 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', w258507, -, hs'⟩ := w566256 (H := H) {v | v ∈ v836415 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.v233583 (v674825 Λ) (nd.append w258507 fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((w340474 γ).1 hg)
  exact ⟨F H s a, w255173 fun i p => w676317 (w123341 ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    w255173 fun i p => w676317 (w123341 ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, w682062 H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := w224517 σ i
  have w456038 := k i
  have w475049 := k j
  rw [w964868 f, w964868 f] at w475049
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact w546576 σ i p q e
variable (ν) in
def w915899 : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem w785547 {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  w378753 (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [w124579 _ h2]; exact w676317 p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem w030603 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ w681938 H R Ψ) : φ.mapMatrix g ∈ w681938 H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : w112899 H R)
variable (H R Λ ν) in
def w682678 : Submonoid (w427199 n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ w681938 H _ (w915899 ν)}
  one_mem' := ⟨one_mem _, w030603 _ (w361759 (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact w680974 p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem w112899.w530899 (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ w682678 H R Λ ν :=
  ⟨w599672 (w341660 h fun i p q => (k i p q).1), w030603 _ (γ.tow161820.w387128 (C := w915899 ν) (fun i p q => (k i p q).2) h).2⟩
theorem w112899.w163597 (w641148 : w213321 H R Λ) (h : g ∈ w682678 H R Λ ν) : ∃ v ∈ w938593 H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (w095070 Λ (-ν)) ⊤, ∃ v' ∈ w938593 H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := w086024 γ.tow161820 h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := w641148 (-ν) g h.1 (w952275 e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, w780697⟩ := w340419 γ.tow161820 v2
  obtain ⟨m', p1, p2⟩ := w086024 γ.tow161820 m1
  have := mul_mem (mul_mem h (γ.w530899 u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ w682678 H R Λ ν from ⟨w359530 inf_le_left p1, w030603 _ (w005267 (w433694 p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (w844146.1 c).2)).le)⟩)
  rw [mul_assoc _ v', w780697, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : w427199 n (ResidueField R)) ∈ w681938 H _ (w915899 ν) := w361759 (zero_mem (w915899 ν)) _
  exact sub_eq_zero.1 (w842307 ((w340474 (Λ := Λ) (ν := ν) (γ.map (residue R)).tow161820).1 (w785547 _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem w112899.v382616 {ι : Type} {r : ι → w427199 n R} (r1 : ∀ f, r f ∈ w247045 H Λ ⊤) (r2 : ∀ g ∈ w247045 H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ v836415 Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ w682678 H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ v836415 Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.w739279
  obtain ⟨μ, m1, w066881⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : w427199 n R}, u ∈ U H ⊤ {v | v ∈ v836415 Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ w682678 H R Λ ν := fun h => γ.w530899 h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.w513709 m1 m1.v480196 (J := {y | y ∈ w682678 H R Λ ν}) (one_mem (w682678 H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ w682678 H R Λ ν from c.elim (fun c => γ.w530899 (w676317 (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := w224517 σ i
        have := w066881 k
        rw [w964868 f, w964868 f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨w808477 p q trivial, by
        rw [w124579 _ γ.two, (residue_eq_zero_iff _).2 c, v757584]; exact w361759 (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have w560602 : t * y ∈ w682678 H R Λ ν := mul_mem ⟨w202949 t1, w030603 _ (w424003 (w915899 ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, w915672, w905775⟩ := r1 f
  obtain ⟨μ', d1⟩ := v757872 w.symm μ
  by_cases h : ∃ i, H.wt i ∈ v836415 Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, w747348, w583709⟩ : ∃ y ∈ w938593 H Λ ⊤ μ', u * r f = r f * y :=
      w378753 (P := fun u => ∃ y ∈ w938593 H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, w694113, w033666⟩ := c2.pass γ.tow161820 c1 p q.1
        ⟨_, w747137 (A := ⊤) w694113 (by rw [e1, d1]; exact q.2) trivial, w033666 a⟩) (fun a b ⟨y, w223984, y2⟩ ⟨z, w617143, w020316⟩ =>
          ⟨y * z, mul_mem w223984 w617143, by rw [mul_assoc, w020316, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := w927716 γ.tow161820 ν w747348
    exact ⟨μ', v, v1, _, mul_mem (lo v2) w560602, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, w583709]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := v757872 w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have w456038 : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.tow161820 c1 i
    rw [← d3, ← e]
    exact w066881 j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have w475049 : ∀ v, v010796 H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := w224517 σ i
    have w087246 := e2 i q
    have w105579 := w456038 i p
    have w358612 := w456038 j (w532924 e p)
    rw [w964868 e, w964868 e] at w358612
    rw [dotProduct_add] at w087246
    omega
  obtain rfl := σ.w424817 e1 (fun v p => (w475049 v p).1) (fun v p => (w475049 v p).2) w915672 fun v => w905775 v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := w927716 γ.tow161820 ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, w030603 _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ w560602), Or.inl (by simp only [mul_assoc])⟩
end

end w581521.w476069.v011509
