module
public import P.M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
namespace w603657
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem w017388 (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem w162194 (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem w493328 {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    w136914 b (w909024 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [w577046 b]
  simp only [w909024]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem w049767 {q m : ℕ} (x : w778835 D q) (j : D) :
    w909024 b m (w136914 b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [w909024]
  rw [w577046 b, Int.cast_natCast]

variable {c : ℝ} (G : w865716 b c)

theorem w975867 (ω : w131897) : G.w641148 G.n ω = w136914 b (G.Z ω) := by
  simp [w865716.w641148, w865716.w705506]

theorem w688566 {k : ℕ} (hk : k < G.n) (ω : w131897) :
    G.w641148 k ω = w136914 b (w909024 b (G.M k) (w136914 b (G.X k ω) + (G.s : 𝓞 L) * G.w641148 (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [w865716.w641148, h, w865716.w705506]
  rw [h']

theorem w222780 (top : w131897 → 𝓞 L) : G.small top G.n = top := by
  simp [w865716.small, w865716.w698976]

theorem v707503 (top : w131897 → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : w131897) :
    G.small top k ω = w136914 b (w909024 b (G.w990750 k) (w136914 b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [w865716.small, h, w865716.w698976]
  rw [h']

theorem w357652 : G.M G.n = G.B₀ := by
  simp [w865716.M]

theorem w660966 {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [w865716.M, w865716.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem w047239 (k : ℕ) : G.w990750 k = G.u * G.M (k + 1) := by
  simp only [w865716.w990750, w865716.M, w865716.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem w533694 {k : ℕ} (hk : k + 1 < G.n) : G.w990750 k = G.s * G.w990750 (k + 1) := by
  simp only [w865716.w990750, w865716.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem w412804 {k : ℕ} (hk : k + 1 = G.n) : G.w990750 k = G.u * G.B₀ := by
  simp only [w865716.w990750, w865716.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem w934726 : G.s = G.u * G.u := by
  simp only [w865716.s, w865716.u]
  ring

theorem w807297 (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.w680596 _

theorem w011089 (k : ℕ) : G.s ∣ G.w990750 k := by
  rw [w047239 G k, w934726 G]
  exact mul_dvd_mul_left _ (w807297 G _)

theorem w199467 : 0 < G.u := pow_pos G.q₀.2.pos _

theorem w540476 : 0 < G.s := pow_pos G.q₀.2.pos _

theorem w046352 {k : ℕ} (hk : k ≤ G.n) (ω : w131897) (j : D) :
    0 ≤ b.repr (G.w641148 k ω) j ∧ b.repr (G.w641148 k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [w688566 G h ω, w577046 b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [w975867 G ω, w577046 b, w357652 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem w762918 {k : ℕ} (hk : k ≤ G.n) (ω : w131897) : w136914 b (w909024 b (G.M k) (G.w641148 k ω)) = G.w641148 k ω :=
  w493328 fun j => w046352 G hk ω j

theorem w952688 {k : ℕ} (hk : k ≤ G.n) (ω : w131897) (j : D) :
    b.repr (G.w641148 k ω) j = ((w909024 b (G.M k) (G.w641148 k ω) j).val : ℤ) := by
  conv_lhs => rw [← w762918 G hk ω]
  rw [w577046 b]

theorem w718636 (top : w131897 → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : w131897) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.w990750 k := by
  rw [v707503 G top hk ω, w577046 b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem w043415 {j : ℕ} (hj : j ≤ G.n) {ω ω' : w131897}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (w512847 : G.Z ω = G.Z ω') :
    G.w705506 j ω = G.w705506 j ω' := by
  induction j with
  | zero => simp [w865716.w705506, w512847]
  | succ j ih =>
    simp only [w865716.w705506]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem w840390 (top : w131897 → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : w131897}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.w698976 top j ω = G.w698976 top j ω' := by
  induction j with
  | zero => simp [w865716.w698976, ht]
  | succ j ih =>
    simp only [w865716.w698976]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem w148365 {k : ℕ} (hk : k ≤ G.n) :
    w704569 (G.w641148 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact w043415 G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem w162941 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    w704569 (G.small (G.w603930 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine w840390 G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [w865716.w603930, hR]

def w816674 {k : ℕ} (hk : k < G.n) :=
  fun ω : w131897 => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.w007812 j ω, G.w065886 j ω))

theorem w445046 {k : ℕ} (hk : k < G.n) : w369767 (v908891 (G.X k) (w816674 G hk)) := by
  have h := w063112.w523873 G.w405995
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      w778835 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem w790065 {k : ℕ} (hk : k < G.n) : w369767 (G.X k) := (w250976.1 (w445046 G hk)).1

theorem w495124 {k : ℕ} (hk : k < G.n) : Indep (G.X k) (w816674 G hk) :=
  (w250976.1 (w445046 G hk)).2.2

theorem w083633 : w369767 G.Z :=
  w063112.w812984 (w250976.1 G.w405995).2.1

theorem w706261 : w369767 G.R :=
  w063112.w812984 (w063112.w949131 (w250976.1 G.w405995).2.1)

theorem w161581 {Γ Δ Θ : Type} {A : w131897 → Γ} {B : w131897 → Δ} {C : w131897 → Θ} (h : w704569 A B) (h' : w704569 B C) :
    w704569 A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem w068776 {k : ℕ} (hk : k < G.n) :
    w704569 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (w816674 G hk) := by
  intro ω ω' h
  simp only [w816674, Prod.mk.injEq] at h
  obtain ⟨hX, w512847, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) w512847
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem w061154 {k : ℕ} (hk : k < G.n) :
    w704569 (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (w816674 G hk) := by
  intro ω ω' h
  simp only [w816674, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem w439905 {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω)) :=
  (w495124 G hk).mono (w063112.w656511 _)
    (w161581 (w063112.w733382 (G.w641148 (k + 1)) (w909024 b (G.M (k + 1))))
      (w161581 (w148365 G (by omega)) (w068776 G hk)))

theorem w415534 (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.w603930 c₀) (k + 1)) :=
  (w495124 G hk).mono (w063112.w656511 _)
    (w161581 (w162941 G c₀ (by omega)) (w061154 G hk))

end w603657
end w865716
end w883580.Field
