import P.M92971
import P.M99259
import P.M85645
import P.M69567
import P.M29590
import P.M17483
import P.M52341
import P.M19762
import P.M24217
set_option autoImplicit false
open MvPolynomial w955610 E291425 w930540 w077334.w618655
open w456828 (w560616 w718892 w433651 w938509 w459084)
open w456828.B.Z (w236634 w034423 w932599 w747348 w053666 w108574 w925887 w122795 w468006 w788286)
open Fintype (card)
open scoped Classical
noncomputable section
namespace w756626.K
namespace w704041

variable {ι σ κ : Type} {g g' : ℕ}
theorem w156576 {P : MvPolynomial σ ℤ} (b : v992012 g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, v992012 g' (f i)) :
    v992012 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := w456828.w283160 σ κ g g' P P
  exact k b f h
theorem w386072 [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, v992012 g (f i)) :
    v992012 (g + card κ) (∑ i, f i) ∧ v992012 (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := w456828.w283160 σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem w220025 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : v992012 g R) (m : σ →₀ ℕ) : v992012 g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := w456828.w283160 σ κ g g 0 0
  exact k R b m
theorem w375114 {P : MvPolynomial σ ℤ} (b : v992012 g P) : v992012 g (-P) ∧ ∀ i, v992012 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := w456828.w283160 σ σ g g P P
  exact ⟨k b, k' b⟩
theorem v356603 (g : ℕ) : g + 65536 ≤ w456828.T 0 g := le_rfl
theorem v379739 (k g : ℕ) : 1 ≤ w456828.T k g := le_trans (by decide : 1 ≤ 65536) (w456828.w896229 k g)
theorem w753228 {k a : ℕ} (h : a ≤ w456828.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (w545763 (c := 0) (w187501 0 g) e)
theorem v594492 (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : w456828.T j (w456828.T k g) ≤ w456828.T n g := w456828.w161764 (w938509 le_rfl) h le_rfl
theorem w285094 {a : w687479} (h : w536022 g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := w495262.w095416.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem w632441 {P : MvPolynomial σ w687479} (h : v071449 g P) : 1 ≤ g := w285094 (h.2 0)

def w645653 (g : ℕ) : Finset w687479 := (w495262.w361913 g).choose
theorem w148229 {a : w687479} : a ∈ w645653 g ↔ w536022 g a := (Set.ext_iff.1 (w495262.w361913 g).choose_spec.1 a).symm
theorem w285198 : card (w645653 g) ≤ w456828.T 10 g := (Fintype.card_coe _).trans_le (w495262.w361913 g).choose_spec.2
theorem v015092 [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ w645653 g) ≤ w456828.T 11 g :=
  Fintype.card_sum.trans_le (w560616 1 10 (.add (.v570375 (w718892 10 c)) (.v570375 w285198)))
theorem w505685 [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ w687479} (h : v071449 g Q) : ∃ P : MvPolynomial (σ ⊕ w645653 g) ℤ,
    v992012 (w456828.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra w687479 B] (ξ : σ → B),
      w337609 (Sum.elim ξ fun n : w645653 g => algebraMap w687479 B n) P = aeval ξ Q := by
  have x : ∀ {j}, w456828.Le j (w456828.T 0 g) g := .v570375 (w433651 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, w148229.2 (h.2 m)⟩),
    w236634 (w523590.w228578 fun m k => w523590.w221899 m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (w523590.v928440 h.1) _).trans
      (w560616 4 0 (.add (.add x .v952775) (.pow (.add x .v952775) (x.v558824 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem w466898 [Fintype ι] {c : ι → w687479} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, w536022 g (c i)) (b : v992012 g H) :
    w536022 (w456828.T 20 g) (w337609 c H) :=
  w678027.v558972.2 ((w930540.v784864 w687479 Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => w678027.v558972.1 (h i)).2.1 _
    ⟨H, 1, b, w747348, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem w729032 [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ w687479} (c : card κ ≤ g) (b : v992012 g H)
    (h : ∀ i, v071449 g (f i)) : v071449 (w456828.T 31 g) (w337609 f H) := by
  refine ⟨(w855200 f H fun i => (h i).1).trans (w560616 1 0 (.mul (.v570375 (w718892 0 b.1)) (.v570375 (w433651 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => w505685 c (h i)
  have r : w337609 f H = w337609 (Sum.elim X fun n : w645653 g => algebraMap w687479 (MvPolynomial κ w687479) n) (aeval F H) :=
    (congrArg (fun c => w337609 c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (w806466 _ F H).symm
  rw [r, w605812 (fun n : w645653 g => (n : w687479))]
  exact (w466898 w285198 (fun n => (w148229.1 n.2).mono (w433651 10 g)) (w220025 (w236634 (w156576 b hF)
    (w560616 2 4 (.add (.v570375 (w433651 4 g)) (.mul (.v570375 (w433651 4 g)) (.v570375 le_rfl))))) m)).mono (v594492 20 10 31)
theorem v774573 [Fintype σ] [Fintype κ] {P : MvPolynomial σ w687479} {f : σ → MvPolynomial κ w687479} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : v071449 g P) (hf : ∀ i, v071449 g (f i)) : v071449 (w456828.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := w505685 c h
  have : v071449 (w456828.T 31 (w456828.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine w729032 (w718892 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (w433651 4 g), (w907492 (w632441 h) (w148229.1 n.2)).mono (w433651 4 g)]
  exact this.mono (v594492 31 4 36)
theorem w880105 [Fintype σ] {P : MvPolynomial σ w687479} {f : σ → MvPolynomial σ w687479} (c : card σ ≤ g) (h : v071449 g P)
    (hf : ∀ i, v071449 g (f i)) (b : ℕ) : v071449 ((w930540.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := w930540.w180749 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (v774573 (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (w930540.w162471 0 (by omega) le_rfl)
theorem w983510 {P : MvPolynomial σ w687479} (h : v071449 g P) (i : σ) : v071449 (w456828.T 21 g) (pderiv i P) := by
  refine ⟨(v592540 P i).1.trans (w718892 21 h.1), fun m => ?_⟩
  have := v356603 g
  obtain e | ⟨m', n, l, e⟩ := (v592540 P i).2 m
  · rw [e]; exact w845910 (v379739 _ _)
  · rw [e]
    exact (w466898 (g := w456828.T 0 g) (Fintype.card_unit.trans_le (v379739 _ _)) (fun _ => (h.2 m').mono (w433651 0 g)) (w236634 (w108574 (w034423 ())
      (w932599 (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (v594492 20 0 21)
theorem w846476 {H : MvPolynomial σ ℤ} (b : v992012 g H) : v071449 (g + 2) (map (algebraMap ℤ w687479) H) :=
  ⟨(w273118 _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), w972207 _, w053666 (g := g + 1) (w236634 (w034423 ()) (by omega))
    (w236634 (w932599 ((w230500 H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem w066285 [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ w687479 | v071449 g P}.encard ≤ (w456828.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ w687479 | v071449 g P} ⊆ (fun H => w337609 (Sum.elim X fun n : w645653 g => algebraMap w687479 (MvPolynomial σ w687479) n) H) ''
      {H | v992012 (w456828.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := w505685 c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((w456828.B.w472507.w074208 _ _).trans (Nat.cast_le.2
    (w938509 (k := 12) (w560616 1 11 (.add (.v570375 (w459084 (by omega) le_rfl)) (.v570375 (v015092 c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : w854558 g (φ ∘ t) (φ β)) : w536890 g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [w468006, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := w269268 _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((w788286 β t H).trans e')
  exact ⟨_, a, w122795 b j, (w468006 ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra w687479 K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent w687479 y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem w092495 : ¬ w536890 g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ w687479).injective_int) P e)
include c
theorem w884572 : (1 ≤ g → ∀ t, w117227 y g (y t)) ∧ ∀ a, w536022 g a → w117227 y g (algebraMap w687479 K a) :=
  (w930540.v784864 K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem w352420 [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, w117227 y g (w l)) {a : K} (h : v005914 g w a) : w117227 y (w456828.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, w858668, w188036⟩ := w505685 c' hp
  obtain ⟨Q, bQ, w137746⟩ := w505685 c' hq
  rw [← w137746 K w] at n e
  rw [← w188036 K w] at e
  refine ((w930540.v784864 K κ (σ ⊕ w645653 g) (w456828.T 11 g) y (Sum.elim w fun n : w645653 g => algebraMap w687479 K n) i (w718892 11 c) (v015092 c') ?_).2.1 a
    ⟨P, Q, w236634 w858668 (w459084 (by omega) le_rfl), w236634 bQ (w459084 (by omega) le_rfl), n, e⟩).mono (v594492 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (w433651 11 g), ((w884572 i c).2 _ (w148229.1 n.2)).mono (w433651 11 g)]
theorem w481141 : {a | w117227 y g a}.encard ≤ (w456828.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := w663793.w361913 (c := g) (w092495 i)
  have x : ∀ {j}, w456828.Le j (w456828.T 0 g) g := .v570375 (w433651 0 g)
  have a : g + card (Option κ) ≤ w456828.T 2 g := by
    rw [Fintype.card_option]; exact w560616 2 0 (.add x (.add (x.v558824 c) .v952775))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (w560616 1 11 (.mul (.v570375 (w938509 (j := 8) (k := 2) a)) (.v570375 (w433651 11 g))))
theorem w436514 {a : K} (h : w117227 y g a) (δ : Derivation w687479 K K) (hδ : ∀ t, w117227 y g (δ (y t))) : w117227 y (w456828.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  obtain ⟨ρ, b, e, n⟩ := w456828.B.w472507.w051283 K κ y a g (w092495 i) h.2
  have x : ∀ {j}, w456828.Le j (w456828.T 0 g) g := .v570375 (w433651 0 g)
  have w023185 : w456828.Le 4 (w456828.T 0 g) (2 * (2 ^ g * g)) := .mul .v952775 (.mul (.pow .v952775 x) x)
  have k := w901613.w983438.v113546 δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((w930540.v784864 K κ (Option κ ⊕ κ) (w456828.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (w718892 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      w236634 (w375114 (w386072 fun t => w108574 (w034423 _) (w925887 ((w375114 b).2 _) _)).1).1 (w560616 6 0 (.add (.add .v952775 w023185) (x.v558824 c))),
      w236634 (w925887 ((w375114 b).2 _) _) (w560616 4 0 w023185), by rw [aeval_rename]; exact n, ?_⟩).mono (v594492 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact w560616 2 0 (.add (.add (x.v558824 c) .v952775) (x.v558824 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (w433651 6 g), (w884572 i (w718892 6 c)).1 (v379739 _ _) t, (hδ t).mono (w433651 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem w926371 [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ w687479} (o : P ≠ 0) (h : v071449 g P) (e : aeval z P = 0) :
    w536890 (w456828.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := w348245 w687479 σ
  have := v356603 g
  have s := (w352420 i (w718892 0 c) (w718892 0 c) ((w884572 i (w718892 0 c)).1 (v379739 _ _)) (w858610 (h.mono (w433651 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ w687479 →ₐ[w687479] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ w687479 →ₐ[w687479] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact w266739 (v594492 32 0 33) r
end w704041
open w704041
theorem w827828 : w316072 := fun K σ κ _ _ _ _ g c => by
  have w205606 : card σ ≤ g := by omega
  have w380176 : card κ ≤ g := by omega
  have := v356603 g
  refine ⟨fun P h => ⟨fun e => ⟨(v926915 P e).trans h.1, fun m => ?_⟩, fun i => (w983510 h i).mono (w753228 le_rfl),
    fun f hf => (v774573 w205606 w380176 h hf).mono (w753228 le_rfl), fun f hf b l => (w880105 w205606 h hf b).mono
      ((w930540.w844177 0 (by omega) le_rfl).trans (w736310 (c := 0) (w187501 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => w846476 b, (w066285 w205606).trans (Nat.cast_le.2 (w753228 le_rfl)),
    (w857491 (w066285 w205606) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (w753228 (k := 23) (w560616 2 21 (.pow .v952775 (.v570375 le_rfl))))),
    fun z ⟨P, o, h, e⟩ => w266739 (w753228 le_rfl) (w926371 w205606 o h e), fun y i => ⟨(w481141 i w380176).trans (Nat.cast_le.2 (w753228 le_rfl)),
      fun w hw => ⟨fun a h => (w352420 i w380176 w205606 hw h).mono (w753228 le_rfl), fun δ hδ l => (w436514 i w380176 (hw l) δ hδ).mono (w753228 le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, w845910 (w632441 h)]
  · rw [w897042]
    exact (v774573 (w718892 0 w205606) (w718892 0 w380176) (h.mono (w433651 0 g)) fun i => w913296 (by omega) _).mono (w753228 (v594492 36 0 37))
  · rw [← w869139 (κ := σ)]
    exact ((v774573 w205606 w205606 h fun i => w907492 (w632441 h) (ha i)).2 0).mono (w753228 le_rfl)
  · rw [← (w830206 f).1]
    exact (w729032 (w718892 0 w205606) (w236634 (w386072 w034423).1 (by omega)) fun l => (hf l).mono (w433651 0 g)).mono (w753228 (v594492 31 0 32))
  · rw [← (w830206 f).2]
    exact (w729032 w205606 (w236634 (w386072 w034423).2 (by omega)) hf).mono (w753228 le_rfl)
end w756626.K
