import P.M50401

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w947002

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def w198232 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem w253934 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → w131897 → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((w198232 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        w523928 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [w198232, w523928]

omit [NeZero p] in
theorem w940459 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : v608917 p)
    (w : Matrix Unit A (v608917 p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    w306335 y * (w198232 a b).map (Int.cast : ℤ → v608917 p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, w306335, w198232, hab, ha]
  · by_cases w777486 : k = b
    · subst w777486
      simp [Matrix.mul_apply, w306335, w198232, hka, hb]
    · simp [Matrix.mul_apply, w306335, w198232, hka, w777486, h0 k hka w777486]

omit [NeZero p] in
theorem w176953 (y : v608917 p) : w012146 (w306335 y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [w306335] using congrFun h0 false

omit [Fact p.Prime] in
theorem w803150 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : w369767 fun ω β =>
             w523928 (Z a) (Z b) 0 β ω := by
  have h := w512847.comp (w080701.w904530 (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [w523928]

def w791235 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem w715805 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have w573381 : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ w573381
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem w439763 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (w791235 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [w791235, ZMod.val_natCast, Nat.mod_eq_of_lt (w715805 h x v)]

theorem w722597 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun w139685 : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        w791235 o m w139685.1 w139685.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [w439763 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem w411734 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    w080701.v040221 p (o + 1) (w791235 o m x v) = x := by
  rw [w080701.v040221, w439763 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def w292807 (p o m : ℕ) : w131897 → ZMod (p ^ (m + 1)) := fun ω =>
  w791235 o m (w080701.v724479 (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (w080701.v724479 (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem w435158 (o m : ℕ) :
    DependsOn (w292807 p o m) (({w080701.v558972 (p ^ (o + 1)) 0, w080701.v558972 (p ^ (m + 1)) 2} :
        Finset v642603) : Set v642603) :=
  fun x y e => by
    simp only [w292807, w080701.v724479]
    rw [e _ (by simp), e _ (by simp)]

theorem w418185 (q l : ℕ) :
    DependsOn (w080701.v724479 q l) (({w080701.v558972 q l} : Finset v642603) : Set v642603) :=
  fun x y e => by
    simp only [w080701.v724479]
    rw [e _ (by simp)]

theorem w436868 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({w080701.v558972 q l} : Finset v642603) {w080701.v558972 q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem w342349 {o m : ℕ} (h : o ≤ m) :
    w369767 fun ω b => w523928 (w292807 p o m) (w080701.v724479 (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have w916319 : ∀ k l : ℕ, w369767 (w080701.v724479 (p ^ (k + 1)) l) := fun k l =>
    (w080701.w834876.1 (w080701.w750216 (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have w574193 : w369767 (w080701.v908891 (w080701.v724479 (p ^ (o + 1)) 0)
      (w080701.v724479 (p ^ (m + 1)) 2)) :=
    w080701.w250976.2 ⟨w916319 o 0, w916319 m 2,
      w080701.w188743 (w418185 _ _) (w418185 _ _)
          (w436868 (by decide))⟩
  have w264725 : w369767 (w080701.v908891 (w080701.v908891 (w080701.v724479 (p ^ (o + 1)) 0)
      (w080701.v724479 (p ^ (m + 1)) 2))
      (w080701.v724479 (p ^ (m + 1)) 1)) :=
    w080701.w250976.2 ⟨w574193, w916319 m 1, w080701.w188743
      (w080701.w063112.w020749 (w418185 _ _) (w418185 _ _))
          (w418185 _ _)
      (Finset.disjoint_union_left.2 ⟨w436868 (by decide), w436868 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (w722597 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (w264725.comp (w080701.w904530 φ hφ)).comp (w080701.w546029 e)
  convert hu using 1
  funext ω b
  cases b <;> simp [w523928, w292807, φ, e]

end w947002

open w947002 in
theorem w527175 : w947002 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ w005195 hξ w474137 A _ _ Z w w512847 _ w681908
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := w681908
  set y := (p : v608917 p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have w829616 := w940459 hab y w ha hb h0
  have hV : w369767 fun ω β => w523928 (Z a) (Z b) 0 β ω := w803150 w512847 hab
  have w509380 : w369767 fun ω α => w080701.v040221 p (o + 1) (Z α ω) :=
      w095198 w512847 (k := fun _ => o + 1) fun _ => hm
  have hVr : w369767 fun ω β => w080701.v040221 p (o + 1) (w523928 (Z a) (Z b) 0 β ω) :=
    w095198 hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (w523928 (Z a) (Z b) 0) (w306335 y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (w198232 a b) (w306335 y) (Pi.single ((), ⟨o, ho⟩) 1) w512847
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (w253934 Z a b) β) ω)
          (w176953 y)
    rw [w253934, w829616] at e
    exact e.symm
  have e2 : w005195 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      w005195 (fun β ω => w080701.v040221 p (o + 1) (w523928 (Z a) (Z b) 0 β ω)) (w306335 y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : w523928 (fun ω => w080701.v040221 p (o + 1) (Z a ω))
        (fun ω => w080701.v040221 p (o + 1) (Z b ω)) 0 =
        fun β ω => w080701.v040221 p (o + 1) (w523928 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [w523928]
    have e := w474137.2.pull (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) (w198232 a b) (w306335 y)
      (Pi.single ((), Fin.last o) 1) w509380
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (w253934 (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (w176953 y)
    rw [w253934, w829616, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have w085608 : w357546 ι (v663444 0 : w617383 p o) = w080701.v724479 (p ^ (o + 1)) 0 := w080701.w037283 ι 0
  have f1 : w357546 ι (v663444 1 : w617383 p m) = w080701.v724479 (p ^ (m + 1)) 1 := w080701.w037283 ι 1
  have H2 : w369767 fun ω β => w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β ω := by
    rw [f1]
    exact w342349 hom
  obtain ⟨g, hg⟩ := w080701.conj' H2.1 hV.1 (w080701.w063112.w664926 H2 hV)
  have back : ∀ β ω, w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β (g.1.symm ω) =
      w523928 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => w080701.v040221 p (o + 1) (w292807 p o m ω)) = w357546 ι (v663444 0 : w617383 p o) := by
    funext ω
    rw [w085608]
    exact w411734 hom _ _
  have w985993 : ∃ I : Finset v642603, w573943 p m ι 1 ∉ I ∧ DependsOn (w292807 p o m) (I : Set v642603) :=
    by
    refine ⟨_, fun hmem => ?_, w435158 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have w808816 : w369767 fun ω β => w080701.v040221 p (o + 1)
      (w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β ω) :=
    w095198 H2 (k := fun _ => o + 1) fun _ => hm
  have w087246 := hξ.2.w163620 (w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0) (w306335 y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (w176953 y)
  have w105579 := w474137.2.w163620 (fun β ω => w080701.v040221 p (o + 1)
      (w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β ω))
    (w306335 y) (Pi.single ((), Fin.last o) 1) g w808816 (w176953 y)
  have v1 : (fun β => w205776 g (w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β)) =
      w523928 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => w205776 g fun ω => w080701.v040221 p (o + 1)
      (w523928 (w292807 p o m) (w357546 ι (v663444 1 : w617383 p m)) 0 β ω)) =
      fun β ω => w080701.v040221 p (o + 1) (w523928 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (w080701.v040221 p (o + 1)) (back β ω)
  rw [v1] at w087246
  rw [v2] at w105579
  refine (w105579.symm.trans ?_).trans w087246
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ w005195 ι
      (w292807 p o m) c t hξ w474137 H1 w985993 H2)

end w439130.w906888.w565755
