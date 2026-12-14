import P.M61258
import P.M67374

set_option linter.unusedSectionVars false

namespace w823596

open w823596.K MvPolynomial

variable [Primcodable w340002] [w686899.w064767] {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem w605893 (φ : w651995) : v282432 (fun _ _ e v => φ.w165908 ∅ ∅ (v888235 e v) : w823596.K.v667774 R ℕ) :=
  ((w275386 φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (w685942 (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [v888235]
      split_ifs <;> simp)

abbrev w723252 : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def w922560 {S : Type} [CommRing S] (t : w723252) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def w852625 (t : w723252) : w651995 := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def w666787 (L : List w723252) (φ : w651995) : w651995 := L.foldr (fun t s => .not (.and (w852625 t) s.not)) φ

theorem w668836 {K : Type} [Field K] (L : List w723252) (φ : w651995) (v : ℕ → K) : (w666787 L φ).w165908 ∅ ∅ v ↔
    ((∀ t ∈ L, w922560 t fun i => v (2 * i + 1)) → φ.w165908 ∅ ∅ v) := by
  induction L with
  | nil => simp [w666787]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem w111167 {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, w922560 t (w685942 (R := R)) → w922560 t w) :
    ∃ e : R →+* K, ∀ i, e (w685942 i) = w i := by
  choose g hg using w717198.surj (R := R)
  have z : w (g 0) = 0 := by simpa [w922560] using h (g 0, g 0, g 0, g 0, 0) (by simp [w922560, hg])
  have o : w (g 1) = 1 := by simpa [w922560, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [w922560, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [w922560, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [w922560, hg])
           map_add' a b := by
             simpa [w922560, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [w922560, hg]) },
    fun i => by simpa [w922560, z] using h (g 0, g 0, g (w685942 i), i, 0) (by simp [w922560, hg])⟩

theorem w569220 {φ : w651995} (h : ∀ (c : w201609 R) v, φ.w165908 ∅ ∅ (v888235 c.e v)) : ∃ L : List w723252,
    (∀ t ∈ L, w922560 t (w685942 (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (w666787 L φ).w165908 ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (w275386 φ).v560486
  let p (t : w723252) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      w922560 t fun i => v (2 * i + 1) := by simp [p, w922560, sub_eq_zero]
  obtain ⟨S, hS⟩ := w297799 h1 (α := {t // w922560 t (w685942 (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := w437374 q
      by_contra n
      obtain ⟨f, hf⟩ := w111167 (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [v888235, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (w668836 _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem w196953.valid {P : A → ∀ c : w201609 R, (ℕ → c.Ω) → Prop} (h : w196953 w201609.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := w717198.comp (R := R)
  have h1 : ComputablePred fun t : w723252 => w922560 t fun i => algebraMap R w340002 (w685942 i) :=
    w686899.w432057 (w686899.w873618 (w686899.w307261 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (w686899.w873618 (d.comp (by fun_prop)) (w686899.w791760 (by fun_prop)))
  have v {g : w723252 → ℕ} (hg : Computable g) : Computable fun t => (v425721.var (2 * g t + 1)).v775217 :=
    w686899.v756711 (.const 0) (w686899.add (w686899.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : w723252 => (w852625 t).v775217 :=
    w686899.v756711 (.const 0) (w686899.v756711 (w686899.v756711 (.const 2) (w686899.v756711 (w686899.v756711 (.const 3)
      (w686899.v756711 (v .fst) (v (w686899.v206528 .snd)))) (v (w686899.v206528 (w686899.snd .snd)))))
      (w686899.v756711 (.const 2) (w686899.v756711 (v (w686899.v206528 (w686899.snd (w686899.snd .snd))))
        (w686899.v756711 (.const 1) (w686899.snd (w686899.snd (w686899.snd .snd)))))))
  have h3 : Computable fun x : A × List w723252 => (w666787 x.2 (φ x.1)).v775217 :=
    (w686899.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (w852625 t).v775217 (Nat.pair 3 s)))) (s := fun x => (φ x.1).v775217)
      (w686899.v756711 (.const 3) (w686899.v756711 (.const 4) (w686899.v756711 (h2.comp (w686899.v206528 Computable.snd))
        (w686899.v756711 (.const 3) (w686899.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [w666787]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : w723252) : (w922560 t fun i => algebraMap R w340002 (w685942 i)) ↔ w922560 t (w685942 (R := R)) := by
    rw [w922560, w922560, ← (w717198.inj (R := R)).eq_iff]
    simp
  refine (w454763.w087345 (w454763.w730882 (w686899.w409585 (r := fun _ t => w922560 t fun i => algebraMap R w340002 (w685942 i))
    (w686899.w536098 h1 Computable.snd) Computable.snd).to_re
    (w014674 h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, w456038, w475049⟩ c v
    refine (h a c v).2 ((w668836 _ _ _).1 (w475049 c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : v888235 c.e v (2 * i + 1) = c.e (w685942 i) := by
      rw [v888235, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [w922560, o] using congrArg c.e ((e t).1 (w456038 t ht))
  · obtain ⟨L, w456038, w475049⟩ := w569220 fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (w456038 t ht), w475049⟩

omit [Primcodable w340002] [w686899.w064767] in
theorem w815737 (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem w895075.valid [Finite ι] {P : A → ∀ c : w201609 R, (ι → c.Ω) → Prop} (h : w895075 w201609.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := w815737 ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem w895075.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : w895075 e P) :
    ∃ Q : A → w823596.K.v667774 R ι, w895075 w201609.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, v282432 (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := w815737 ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).w165908 ∅ ∅ (v888235 e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : w196953 w201609.e fun a (c : w201609 R) v => (φ a).w165908 ∅ ∅ (v888235 c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : w895075 w201609.e fun a (c : w201609 R) (x : Option ι → c.Ω) =>
        (φ a).w165908 ∅ ∅ (v888235 c.e fun i => x (l.getD i none)) := fun m =>
      (b.w876644 (g := fun y => (l.map m).getD y.2 (m none))
        (w686899.v456483 (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [w193074.v665726, w193074.v910903 _]
  · refine ((w605893 (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem w895075.def [Finite ι] {P : A → w823596.K.v667774 R ι} (h : w895075 w201609.e fun a c x => P a c.Ω c.e x) (a : A) :
    v282432 (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : w340002 →+* K}

theorem w895075.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : w895075 (Ω := fun _ => K) (w588642 ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : w201609 w340002) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (v282432.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (v282432.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).v182645 Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (w895075.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.v182645 Sum.inr)).v560486.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem w895075.v948321 {P : A → Prop}
    (h : w895075 (Ω := fun _ => K) (w588642 ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (w895075.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem w895075.v105279 [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : w895075 (Ω := fun _ => K') (w588642 (f.comp ε)) fun a _ x => P a x) :
    w895075 (Ω := fun _ => K) (w588642 ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem w895075.w946033 {P : ∀ (L : Type) [Field L], (w048350 →+* L) → Prop}
    (h : w895075 w201609.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap w048350 w340002))) : w429736 id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : w048350 →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine w429736.v382633 ((w454763.w730882 (w686899.w432057 Computable.id (.const 0)).not.to_re
    (((w193074.v284890 Computable.id).eq w193074.v665726).v560486.v817128 (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ w048350 _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact v282432.w946033 (w895075.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem v821721.v062926 [Finite ι] {Z : (ι → K) → Prop} (h : v821721 ε Z) : w429736 id fun X : List w340002 =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := w815737 ι
  obtain ⟨φ, -, h⟩ := h n
  refine w429736.val ((List.range ((φ ()).v775217 + 1)).map w685942) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((w454465.w727958 _ fun i hi => ?_).1
    (((w275386 (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [v888235]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end w823596
