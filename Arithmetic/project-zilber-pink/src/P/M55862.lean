import P.M03694

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w175992
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w243304.Q (w773418 w555095 w336578 w722621 w246875 w657491 w221738)
open w581521.LT.A (B w532108 v930430 w977481 w099627)
open w581521.w933418.w959494 (w121806)
open w581521.w234091 (w892880 w277309 w680328 w143237 w106430 w776185 w964141 w825642 w125699 w917721 w983224)
open w581521.w234091.v747052 (w418333)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 v083616 w015331 w605271 w581013)
open w581521.Top.w782741 (w947256 w544209 w287734 w891840 w352397)

variable {N M d j p : ℕ} {D D₁ : w063846} {c z : w295602 D.n ℝ} {𝔱 U : w508236 D.n} {w141602 : w508236 D₁.n} {φ : w892880 D.n D₁.n ℤ} {v : v921748 p}
theorem w658188 {m n : ℕ} (hp : p.Prime) (h : m ≤ n) (a : M ∈ w015331 n p) : M ∈ w015331 m p := ⟨a.1, fun l b e k => a.2 l b e (by
  have := Fact.mk b
  rw [card_GL_field, ZMod.card, hp.dvd_mul] at k ⊢
  refine k.imp_right fun k => ?_
  obtain ⟨i, -, k⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine (k.mul_right (l ^ r)).trans ?_
  rw [Nat.sub_mul, ← pow_add, ← pow_add]
  exact Finset.dvd_prod_of_mem (fun i : Fin (m + r) => l ^ (m + r) - l ^ (i : ℕ)) (Finset.mem_univ (i.addNat r)))⟩
theorem w656906 {O : Subring ℂ} {a : ℂ} : a ∈ (w835813 O N).I ↔ ∃ w ∈ O, a = N * w := exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem w066512 {O : Subring ℂ} (h : M ∣ N) : (N : ℂ) ∈ (w835813 O M).I := let ⟨r, e⟩ := h; w656906.2 ⟨r, natCast_mem _ r, by simp [e]⟩
theorem w634397 (J : w885902) (e : J.O = v.V.toSubring) (hp : p.Prime) (h : d.Coprime p) {a : ℂ} (k : d * a ∈ J.I) : a ∈ J.I := by
  have u := w458324 (v := v) hp h
  have := J.mul (d : ℂ)⁻¹ (e ▸ (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one])) _ k
  rwa [inv_mul_cancel_left₀ fun z => by simp [z] at u] at this
theorem w802257 {a} {y} (h : w776185 D y (w684624 a)) : D.w046811 y *ᵥ v930430 a = 0 :=
  w106930 a ▸ (LT.A.w442634 y (w729349 (w684624 a))).symm.trans ((congrArg v337716 h).trans (funext fun _ => Complex.ofReal_zero))
theorem w689706 (y : w295602 D.n ℝ) (ω ω' : ℂ) : 1 + (ω - 1) • D.pm y + (ω' - 1) • D.v132842 y =
    1 + (Complex.I * (ω - ω') / 2) • D.w046811 y + (1 - (ω + ω') / 2) • D.w046811 y ^ 2 := by
  rw [w063846.pm, w063846.v132842]; match_scalars <;> ring

section
variable (l : w426908 c 𝔱 U D₁ w141602 φ z)
include l
theorem v034202 : ∃ ψ : w892880 D₁.n D.n ℤ, ψ * φ = 1 ∧ ∀ x ∈ U, w277309 φ *ᵥ w277309 ψ *ᵥ x = x := by
  obtain ⟨P, hP⟩ := w237499 U
  choose x hx using fun j => (l.w384715.2.2 (P *ᵥ Pi.single j 1)).1 (w680328 P _ ▸ (hP _).1)
  have e : φ * of (fun i j => x j i) = P := ext_of_mulVec_single fun j => by rw [hx, ← mulVec_mulVec, mulVec_single_one]; rfl
  refine ⟨of fun i j => x j i, w947256 l.w384715.2.1 ?_, fun y u => by rw [mulVec_mulVec, ← w418333, e, (hP y).2 u]⟩
  rw [← Matrix.mul_assoc, e, Matrix.mul_one]
  exact ext_iff_mulVec.2 fun a => w143237 (by rw [← mulVec_mulVec, w680328 P]; exact (hP _).2 ((l.w384715.2.2 _).2 ⟨a, rfl⟩))
theorem w034530 {x} (h : w977481 φ *ᵥ x = 0) : x = 0 := by
  obtain ⟨ψ, e, -⟩ := v034202 l
  rw [← one_mulVec x, ← Matrix.map_one (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_one, ← e]
  exact (congrArg (· *ᵥ x) (w828538 ψ φ)).trans (by rw [← mulVec_mulVec, h, mulVec_zero])
theorem v633381 (x) : w277309 φ *ᵥ x ∈ U := (w352397 l.w384715.2.2).ge ⟨x, trivial, rfl⟩
theorem w115587 : c = w343542 (w277309 φ) *ᵥ D₁.y₀ + z := (w891840 φ).symm ▸ l.pt.1
theorem v654344 (y) : D.w046811 (w343542 (w277309 φ) *ᵥ y + z) * w977481 φ = w977481 φ * D₁.w046811 y := by
  have := congrArg (·.map Complex.ofRealHom) (w036532 l.w384715.1 y)
  simp only [Matrix.map_mul] at this
  rw [w063846.w046811, w063846.w046811, w108612, w108612, show w977481 φ = (w343542 (w277309 φ)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [w977481, w343542]]
  exact this
theorem w196419 : D.w046811 c * w977481 φ = w977481 φ * D₁.w046811 D₁.y₀ := (congrArg (D.w046811 · * w977481 φ) (w115587 l)).trans (v654344 l _)
theorem v385814 {ψ : w892880 D₁.n D.n ℤ} (h2 : ∀ x ∈ U, w277309 φ *ᵥ w277309 ψ *ᵥ x = x) {α} (h : D.Hom D α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a) :
    α * w277309 φ = w277309 φ * (w277309 ψ * α * w277309 φ) ∧ D₁.Hom D₁ (w277309 ψ * α * w277309 φ) := by
  have e : α * w277309 φ = w277309 φ * (w277309 ψ * α * w277309 φ) := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec]; exact (h2 _ (w374330 l.one.2.1 l.one.2.2.2.1 h.1 f (v633381 l x))).symm
  generalize w277309 ψ * α * w277309 φ = β at e ⊢
  have iq := w544209 l.w384715.2.1
  have lie : ∀ x, w277309 φ * ad D₁.L ℚ x = ad D.L ℚ (w277309 φ *ᵥ x) * w277309 φ := l.w384715.1.lie
  refine ⟨e, fun x => w947256 (φ := w277309 φ) (LinearMap.ker_eq_bot.1 iq) ?_, fun y u => ?_⟩
  · rw [← Matrix.mul_assoc (w277309 φ) β, ← e, Matrix.mul_assoc α, lie, ← Matrix.mul_assoc α, h.1, ← Matrix.mul_assoc (w277309 φ), lie,
      Matrix.mul_assoc, Matrix.mul_assoc, e, mulVec_mulVec, mulVec_mulVec, e]
  have w882505 : z ∈ w398963 𝔱 := (add_mem_cancel_left (w156905.2 (l.tor.le.trans inf_le_right)
    ((w211200 _).ge ⟨_, l.one.1.1.1.2.2, rfl⟩))).1 ((w115587 l).subst (motive := (· ∈ w398963 𝔱)) l.one.2.1.1.2.2)
  have az : w343542 α *ᵥ z = z :=
    w934931 (W := LinearMap.eqLocus (w343542 α).mulVecLin .id).2 (fun a o => (w506176 α a).trans (congrArg _ (f a o))) w882505
  have k : w343542 α *ᵥ (w343542 (w277309 φ) *ᵥ y + z) = w343542 (w277309 φ) *ᵥ w343542 β *ᵥ y + z := by
    rw [mulVec_add, az, mulVec_mulVec, ← w932100, e, w932100, ← mulVec_mulVec]
  obtain ⟨y', u', q⟩ := l.pt.2.le (show w343542 (w277309 φ) *ᵥ w343542 β *ᵥ y + z ∈ D.v460018 U c from ⟨k ▸ h.2 _ (l.w384715.1.mem y u), by
    rw [congrArg (_ - ·) (w115587 l), add_sub_add_right_eq_sub, ← mulVec_sub]
    exact w034229.1 (w156905.2 (fun x _ => v633381 l x) w889875)⟩)
  rw [← w891840] at q
  exact (w287734 iq (add_right_cancel q)).subst (motive := (· ∈ D₁.X)) u'
theorem v163401 {δ : w427199 D.n ℚ} (t : w568236 v c 𝔱 δ) : ∃ δ₁ : w427199 D₁.n ℚ, w568236 v D₁.y₀ w141602 δ₁ ∧ δ * w277309 φ = w277309 φ * δ₁ := by
  obtain ⟨ψ, h1, h2⟩ := v034202 l
  obtain ⟨⟨j, w271445, hm, β, hb, w674330, w399631, w807418⟩, f, ⟨k, A, e⟩, ty⟩ := t
  obtain ⟨a1, a2⟩ := v385814 l h2 hm f
  obtain ⟨w747348, w583709⟩ := v385814 l h2 hb fun a u => (congrArg (β *ᵥ ·) (f a u)).symm.trans (by rw [mulVec_mulVec, w674330, one_mulVec])
  have w087246 : w277309 ψ * w277309 φ = 1 := by rw [← w418333, h1]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have sc : ∀ X : w427199 D.n ℚ, (∀ i k, ((p ^ j : ℕ) * X i k).den = 1) → ∀ i k, ((p ^ j : ℕ) * (w277309 ψ * X * w277309 φ) i k).den = 1 :=
    fun X h => let ⟨A, e⟩ := w773418.1 h; w773418.2 ⟨ψ * A * φ, by rw [w418333, w418333, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  refine ⟨_, ⟨⟨j, w271445, a2, _, w583709, by rw [Matrix.mul_assoc, ← a1, Matrix.mul_assoc, ← Matrix.mul_assoc β, w674330, Matrix.one_mul, w087246],
    by rw [Matrix.mul_assoc, ← w747348, Matrix.mul_assoc, ← Matrix.mul_assoc δ, w399631, Matrix.one_mul, w087246],
    fun i k => ⟨sc δ (fun i k => (w807418 i k).1) i k, sc β (fun i k => (w807418 k i).2) k i⟩⟩, fun a u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, f (w277309 φ *ᵥ a) (l.tor.le ⟨a, u, rfl⟩).2, mulVec_mulVec, w087246, one_mulVec],
    ⟨k, ψ * A * φ, ?_⟩, fun x r s x0 w w' => ty (w977481 φ *ᵥ x) r s (mt (w034530 l) x0) ?_ ?_⟩, a1⟩
  · show _ = _ • w277309 _
    rw [w418333, w418333, ← Matrix.smul_mul, ← Matrix.mul_smul, ← show _ = _ • w277309 A from e, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, w087246]
  · rw [w758509, smul_mulVec] at w ⊢
    rw [← mulVec_smul (w977481 φ), ← w, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (_ • · *ᵥ x) (w196419 l)
  · rw [← mulVec_smul, ← w', mulVec_mulVec, mulVec_mulVec, w382967 a1]
theorem v105279 (J : w885902) (hN : (N : ℂ) ∈ J.I) {g : w427199 D.n ℂ} {g₁ : w427199 D₁.n ℂ} {u : w427199 D.n ℤ} {u₁ : w427199 D₁.n ℤ} (e : g * w977481 φ = w977481 φ * g₁)
    (cg : w217210 N (u * φ) (φ * u₁)) {x : w295602 D.n ℂ} (a : x ∈ v015092 U) (o : ∀ i, x i ∈ J.O) 
    (k : ∀ x₁ : w295602 D₁.n ℂ, (∀ i, x₁ i ∈ J.O) → w977481 φ *ᵥ x₁ = x → ∀ i, ((g₁ - w977481 u₁) *ᵥ x₁) i ∈ J.I) (i) :
    ((g - w977481 u) *ᵥ x) i ∈ J.I := by
  obtain ⟨ψ, -, h⟩ := v034202 l
  have q : w977481 φ *ᵥ w977481 ψ *ᵥ x = x := w121806 (V := LinearMap.eqLocus ((w977481 φ).mulVecLin ∘ₗ (w977481 ψ).mulVecLin) .id).2 (fun a u =>
    ((LT.A.w728465 φ _).trans (congrArg _ (LT.A.w728465 ψ a))).symm.trans (congrArg _ (h a u))) a
  have w802905 := J.w215611 (J.w676561 ψ) o
  generalize w977481 ψ *ᵥ x = y at q w802905
  subst q
  rw [show (g - w977481 u) *ᵥ w977481 φ *ᵥ y = w977481 φ *ᵥ (g₁ - w977481 u₁) *ᵥ y - (w977481 (u * φ) - w977481 (φ * u₁)) *ᵥ y by
    rw [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, w828538, w828538, Matrix.sub_mul, Matrix.mul_sub, e, sub_sub_sub_cancel_right]]
  exact sub_mem (J.w354858 (J.w676561 φ) (k y w802905 rfl) i) (J.v463679 (J.v694194 hN cg) w802905 i)
theorem w040962 (w924829 : F.w311857) (w130284 : w234091.w825489) (pc : w234091.w516496) {C : D.v410370} {C₁ : D₁.v410370} {σ u u₁} (m₁ : C₁.w180751 σ D₁.y₀ D₁.y₀ u₁)
    (m : C.w180751 σ c c u) (hN : 0 < N) : w217210 N (u N * φ) (φ * u₁ N) := fun i k => by
  obtain ⟨b, A, -, e, h, h'⟩ := v473848 w924829 w130284 (pc D₁ D C₁ C) ((w115587 l).symm.subst (motive := w234091.w287700 D₁ D ⊤ (w277309 φ) D₁.y₀)
    (w535553 l.w384715.1 l.one.1.2.1)) m₁ m hN (a := Pi.single k 1) trivial (w680328 φ _)
  obtain rfl := w143237 (e.trans (w680328 φ b).symm)
  have := dvd_sub (h' i) (w837436 φ h i)
  rwa [← Pi.sub_apply, mulVec_sub, sub_sub_sub_cancel_right, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, mulVec_single_one] at this
end

theorem w098349 : w823596 D 1 := ⟨one_mul _, fun x => by simp⟩
variable (hp : p.Prime) (b : w524132 D c 𝔱) (G : v893965 c 𝔱 d) (dp : d.Coprime p) {C : D.v410370} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  (m : C.w180751 σ c c u)
include hp b G dp m
theorem w412269 {E} (ce : w823596 D E) (kl : ∀ x, w564480 D x ↔ E *ᵥ x = x) (w430807 : ∀ i j, E i j ∈ v.V) {δ : w427199 D.n ℚ} (hm : w954675 D.L δ)
    (fx : ∀ a, w776185 D c a → v083616 δ *ᵥ LT.A.v083616 a = LT.A.v083616 a) (M0 : 0 < M * d) (h : ∀ U, w014786 c 𝔱 U → ∃ (D₁ : w063846) (w141602 : _)
      (φ : w892880 D.n D₁.n ℤ) (z : _) (δ₁ : w427199 D₁.n ℚ) (u₁ : w427199 D₁.n ℤ),
      w426908 c 𝔱 U D₁ w141602 φ z ∧ δ * w277309 φ = w277309 φ * δ₁ ∧ w217210 (M * d * p ^ j) (u (M * d * p ^ j) * φ) (φ * u₁) ∧ w822690 v (M * d) j δ₁ (w277309 u₁)) :
    w822690 v M j δ (w277309 (u (M * p ^ j))) := by
  have w314287 := mul_pos M0 (pow_pos hp.pos j)
  have wf := (C.wf _ _ _ _ m).2.2.2.2 _ w314287
  have hc : w954675 D.L (v083616 δ) := Top.U.w949582.v508012 ℂ hm
  have co := w125699 (w555095 m (M * p ^ j) _ w314287 ⟨d, mul_right_comm _ _ _⟩)
  have fx' : ∀ a, (∀ y ∈ D.X, w776185 D y (w684624 a)) → v083616 δ *ᵥ v930430 a = v930430 a := fun a r => w106930 a ▸ fx _ (r c b.1.1)
  refine ⟨(w470265 hp.ne_zero).2 fun i k => ?_, fun x o r i => ?_⟩
  · have n := w066512 (O := v116123 p) (Dvd.intro (p ^ j) (rfl (a := M * d * p ^ j)))
    obtain ⟨w, w247127, w187560⟩ := w656906.1 (v537254 _ b G n wf hc w098349 (w838845 _)
      (fun a r => ⟨one_mulVec _, fx' a r⟩) (fun U r x a o _ => by
        obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
        exact v105279 l _ n (w382967 e) cg a o fun x₁ o₁ _ => w885902.v463679 _ (w634649 _ ▸ (w470265 hp.ne_zero).1 s.1) o₁) i k)
    rw [mul_one, Nat.cast_mul, mul_comm _ (d : ℂ), mul_assoc (d : ℂ), mul_right_inj' (Nat.cast_ne_zero.2 (pos_of_mul_pos_right M0
      M.zero_le).ne')] at w187560
    have := add_mem (w656906.2 ⟨w, w247127, w187560⟩) (w885902.v694194 _ (w066512 (Dvd.intro _ rfl)) co i k)
    rwa [← Matrix.add_apply, sub_add_sub_cancel, ← w634649] at this
  have n := w066512 (O := v.V.toSubring) (Dvd.intro_left (M * d) (rfl (a := M * d * p ^ j)))
  have := add_mem (w885902.v463679 _ (fun i k => w634397 _ rfl hp dp (v537254 _ b G n wf hc ce w430807
    (fun a r => ⟨(kl _).1 fun y t => w802257 (r y t), fx' a r⟩) (fun U r x a o q => by
      obtain ⟨_, _, _, _, _, _, l, e, cg, s⟩ := h U r
      refine v105279 l _ n (w382967 e) cg a o fun x₁ o₁ t i => w656906.2 ?_
      rw [← w634649, ← w642257, Nat.cast_pow]
      exact s.2 x₁ o₁ (fun y w => w034530 l (by
        rw [mulVec_mulVec, ← v654344 l, ← mulVec_mulVec, t, (kl x).2 q _ (l.w384715.1.mem y w)])) i) i k)) o i)
    (w885902.v463679 _ (w885902.v694194 _ (w066512 (Dvd.intro_left _ rfl)) co) o i)
  rw [← mulVec_mulVec, (kl x).1 r, ← Pi.add_apply, ← add_mulVec, sub_add_sub_cancel, w656906, Nat.cast_pow, ← w634649] at this
  exact (w642257 _ _).symm ▸ this
theorem w097175 {ω ω' : ℂ} (e : ω * ω' = 1) (h : ∀ U, w014786 c 𝔱 U → ∃ (D₁ : w063846) (w141602 : _) (φ : w892880 D.n D₁.n ℤ) (z : _) (u₁ : w427199 D₁.n ℤ),
      w426908 c 𝔱 U D₁ w141602 φ z ∧ w217210 p (u p * φ) (φ * u₁) ∧
      ∀ i j, v.V.valuation ((v083616 (w277309 u₁) - (1 + (ω - 1) • D₁.pm D₁.y₀ + (ω' - 1) • D₁.v132842 D₁.y₀) : w427199 D₁.n ℂ) i j) < 1) (i k) :
    v.V.valuation ((v083616 (w277309 (u p)) - (1 + (ω - 1) • D.pm c + (ω' - 1) • D.v132842 c)) i k) < 1 := by
  have w169351 : ∀ {n : ℕ} (A : w427199 n ℤ) (X : w427199 n ℂ) i j, v.V.valuation ((v083616 (w277309 A) - X) i j) < 1 ↔ (X - w977481 A) i j ∈ (w382937 v.V).I :=
    fun A X i j => by rw [w634649, Matrix.sub_apply, v.V.valuation.map_sub_swap]; rfl
  simp only [w689706, w169351] at h ⊢
  have := w634397 (w382937 v.V) rfl hp dp (v537254 (w382937 v.V) b G v.lt ((C.wf _ _ _ _ m).2.2.2.2 _ hp.pos)
    (w645499 (w178239 (connectedComponentIn_subset _ _ b.1.1)) (a := Complex.I * (ω - ω') / 2) (b := 1 - (ω + ω') / 2)
      (by linear_combination e + (ω - ω') ^ 2 / 4 * Complex.I_sq)) w098349 (w838845 _) (fun a r => ⟨one_mulVec _, by
        have : ad D.L ℂ (v337716 c) *ᵥ v930430 a = 0 := w802257 (r c b.1.1)
        simp only [add_mulVec, smul_mulVec, one_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]⟩)
    (fun U r x a o _ => by
      obtain ⟨D₁, _, φ, _, _, l, cg, s⟩ := h U r
      have q : ad D.L ℂ (v337716 c) * w977481 φ = _ := w196419 l
      refine v105279 l (w382937 v.V) v.lt ?_ cg a o fun x₁ o₁ _ => w885902.v463679 (w382937 v.V) s o₁
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, q]
      rw [← Matrix.mul_assoc (ad D.L ℂ _), q, Matrix.mul_assoc]) i k)
  rwa [mul_one] at this

omit hp b G dp m
theorem w663232 : w429750 := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ w924829 w130284 w331580 w249014 w072722 - sub rc w559951 D C c 𝔱 ⟨S⟩ b
  obtain ⟨d, d0, G⟩ := gen sp b
  obtain ⟨E, ce, kl, w430807⟩ := w314679 D
  have : Finite {U // w014786 c 𝔱 U} := (w072722 D c 𝔱 b).2.1
  choose D₁ w141602 φ z l using fun U : {U // w014786 c 𝔱 U} => sub D c 𝔱 U b U.2
  choose K f k using fun U => w249014 (D₁ U) (S.C _) _ 3 (w072722 _ _ _ (l U).one.1.1).1 three_pos dvd_rfl
  have mk := w376479 fun U => w423463 (w331580.1 (K U) (f U)) fun p v _ h σ t => (k U σ (h σ t)).2.1
  have r := fun U => rc _ (S.C _) _ (l U).one.1
  have o : w954675 D.L (1 : w427199 D.n ℚ) ∧ ∀ a, w776185 D c a → v083616 1 *ᵥ LT.A.v083616 a = LT.A.v083616 a := ⟨fun x => by simp, fun a _ => by rw [w501138, one_mulVec]⟩
  have a := w675419 (w675419 mk w430807) (w675419 (w330143 d0) (w330143 three_pos))
  refine ⟨⟨w423463 (w675419 (w675419 a (w736680 (w336578 D.n d0))) (w376479 fun U => (r U).1))
      fun p v hp ⟨⟨⟨⟨mk, w430807⟩, dp, _⟩, al⟩, h⟩ M w243174 σ u F m => w412269 hp b G dp m ce kl w430807 o.1 o.2 (mul_pos w243174.1 d0) fun U t => ?_,
    w748473 (ι := _ ⊕ _) (R := Sum.elim _ fun U p v => w565168 (K U) v.V p) (Sum.forall.2 ⟨fun U => (r U).2, fun U =>
      ⟨K U, f U, 1, one_pos, fun _ _ _ _ _ _ s => s⟩⟩) a fun p v hp h ⟨⟨mk, w430807⟩, dp, w042049⟩ M j w335936 => ?_⟩,
    w748473 (fun U => w559951 _ (S.C _) _ (l U).one.1) a fun p v hp h ⟨⟨mk, _⟩, dp, _⟩ σ u π F m e => w097175 hp b G dp m ?_ fun U t => ?_⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, w040962 (l _) w924829 w130284 pc m₁ m (by simpa using ⟨w243174.1, d0⟩), h _ _ (w658188 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (w544209 (l ⟨U, t⟩).w384715.2.1))) (w722621 w243174 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using w335936))) d0
    have w314287 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => w412269 hp b G dp m ce kl w430807 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      w412269 hp b G dp m ce kl w430807 ty.1.choose_spec.2.1.1 (fun _ => w046201 hp w042049 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, w040962 (l _) w924829 w130284 pc m₁ m w314287, (h (.inl ⟨U, t⟩) _ j (w335936.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨h (.inr ⟨U, t⟩), F⟩)
      obtain ⟨δ₁, t₁, e⟩ := v163401 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, w040962 (l _) w924829 w130284 pc m₁ m w314287, (h (.inl ⟨U, t⟩) _ j (w335936.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, w040962 (l _) w924829 w130284 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end w581521.w243304.w175992
