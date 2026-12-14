import P.M03519
import P.M12834
import P.M90463
import P.M17148

set_option autoImplicit false
noncomputable section
namespace w581521.w323815
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (w940399 v159054 v083616)
open w692049 (w277309)
variable {D : w063846} {C : D.v410370} {p d : ℕ} {α β : w427199 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : w295602 D.n ℝ} {u : ℕ → w427199 D.n ℤ}

theorem v133105 (w109143 : w476069.w781405) : w976962 := fun _ _ H s => (w320304 w109143 s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ w476069.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ w476069.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ w476069.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ w476069.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (w179757 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          w476069.w558780 (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem v777704 (w874362 : w476069.w334230) (w255345 : w753542) (w292208 : w983227) : w226838 := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.w404988 (L.w084195 D.mem) (e ▸ σ.w825663) f1 f2
  exact (B.w214139 s1 f2 (B.w014646.1 (B.w986572 h3 w874362 w255345 (w295128 h q)))).imp fun _ v => ⟨B.w847157 w292208 σ (e ▸ v.1), v.2⟩
theorem w819370 (h : ∀ A, (∀ y ∈ D.X, w234091.w776185 D y (w684624 A)) → α *ᵥ w684624 A = w684624 A) : w934137 D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : w684624 A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [w234091.w776185, e', show w729349 ((b.1 : ℚ) • a) = (b.1 : ℝ) • w729349 a from funext fun i => by simp [w729349], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem w387164 {γ : w473129 D.n} (g : γ ∈ D.w499190 3) (h : y ∈ D.X) : C.w180751 (.refl ℂ) y (v089970 γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem w503544 : w837439 := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => w819370 fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (w387164 g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : w427199 D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = v083616 α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (w045393 _ α x).symm
    have z : ∀ y ∈ D.X, w234091.w776185 D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * v083616 α = E * v083616 β from q, sub_self]) y c) i
      simpa [w063846.w046811, ad, mulVec, dotProduct, Matrix.sum_apply, v337716, w729349, w] using this)
    have k : ∀ {d α}, w940399 D D d α → w934137 D α → (α *ᵥ x) ⬝ᵥ w825663 D.L ℚ *ᵥ w = x ⬝ᵥ w825663 D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.w954675.w825663 h.2.1.1 (w518282 h)]
    have o : w ⬝ᵥ w825663 D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := w729349 w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, w825663, w729349] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem w034652 : w508836 := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, v089970 γ y ∈ D.X := fun γ g y X => w149260 γ y ▸ (w316940 g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (w387164 (inv_mem g) (x γ g y X)) ((w303234 γ y).symm ▸ m)) M j c
  have e : ∀ U, w277309 γ₁.1 * (α * w277309 γ.1) - w277309 U = (w277309 γ₁.1 * α - w277309 (U * γ⁻¹.1)) * w277309 γ.1 := fun U => by
    rw [sub_mul, ← w418333, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((w354353 α _ y).trans (congrArg _ (w149260 γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (w418333 _ _).symm)))
  · rw [show w933418.w277309 γ₁.1 * (α * w933418.w277309 γ.1) - w933418.w277309 (u _) = _ from e _, w728465, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, v083616 (w277309 γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [w277309]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.w883293 (Rat.castHom ℂ) (w316940 g).2.1.1 (v337716 (v089970 γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← w303234 γ⁻¹ y, inv_inv, w063846.w046811]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [v337716, v089970, w430843, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem w775067 (m : C.w180751 σ y y' u) : ∃ a : w427199 D.n (w119390 p), w977758 u a :=
  v054060 v387606 (fun M => w342685 p (w277309 (u M))) fun M M' c _ d => w818611 ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem w457324 (m : C.w180751 σ y y' u) (l : w977758 u (w342685 p β)) : w934137 D β := w819370 fun A t => funext fun i =>
  have k : w977758 (fun _ => of fun i _ => A i) (w342685 p (w277309 (of fun i _ => A i))) := fun _ _ _ => w608540
  congrFun₂ (w897329 ((w439922 _ _).trans (w683180 h3 (w502637 l k)
    (w196770 k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem w062085 (c : d.Coprime p) (l : w977758 u (w342685 p β)) (h : ∃ A, w277309 A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, w277309 A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := w557443 one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [w277309, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem w059429 (fn : w365847) : w943397 := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : w977758 u (w342685 p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.w602365.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := w003214 (fun _ => w688415 (u (3 * M))) (w977139 (inv_mem (((s.w719260 M 0 k).1 c c (w925025 (w201943 (w972745 a)))).2 γ g a).1) hp)
    have t' := w769196 (fun _ => w719297 γ⁻¹) (w480588 hp b)
    rw [← w439922, ← mul_assoc, ← show w430843 _ = _ * w933418.w277309 _ from w697218 _ γ, inv_mul_cancel, w658983, one_mul] at t'
    rw [one_mul] at t
    exact w917721 (w818611 ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (w218201 (Dvd.intro_left 3 rfl) (w125699 (w917721 t' t)))
  refine ⟨w457324 h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := w991203.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := w775067 (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.w180751 σ (v159054 α⁻¹ (v159054 α c)) c u by
    rwa [← w354353, w840396 hk, w221738])
  have q := w472098 h3 t l l'
  have i : β' * α' = 1 := w897329 (w632848 h3 (w803180 hd) (by
    rw [w439922, mul_assoc, q, ← mul_assoc, w472098 h3 t' l' l, mul_assoc, w753809 hk, w410623, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := w991203.2 ⟨d0, mul_eq_one_comm.1 i, g, g', w805287 t mk h4, w805287 t' m' h5⟩
  obtain rfl : w342685 p (α' * δ * α⁻¹) = a := by rw [w439922, w439922, q, mul_assoc, w735497 hk, mul_one]
  have hb := w138600 (w138600 hk' hd) (w991288 hk)
  obtain ⟨-, w747348, w583709, w462446, w810668, w623347⟩ := w991203.1 hb
  obtain ⟨w, w383109, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := w775067 (p := p) w383109
  obtain rfl : b = _ := (inv_eq_left_inv (w683180 h3 (w502637 lb l') fun M M0 _ => by
    rw [← w410623, ← w086039]; exact w818611 (hw M M0))).symm.trans (w803080 hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, w840396 hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨w991203.2 ⟨hp.pos, w747348, w583709, w462446, w062085 k l' w810668, w062085 k lb w623347⟩, w086039 ▸ w557443 three_pos
    (w917721 (w125699 (l' 3 three_pos (w915672 h3))) (w818611 (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, w457324 h3 m' l'⟩

end w581521.w323815
