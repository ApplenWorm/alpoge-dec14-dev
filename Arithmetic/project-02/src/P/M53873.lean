import P.M58238
import P.M47916

noncomputable section
namespace w439130.w285463.v296206.v084879
open Polynomial IntermediateField KaehlerDifferential NumberField Height w705092

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem w617065 (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem w188078 (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := w772669 (w713358 hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (w617065 (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem w738440 (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (w772669 (w602033 hW h') ih) (w772669 (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem w674633 (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • v440608 k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (w644468 : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', w340981⟩ := w963491 hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, w644468, w340981, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← w193802, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (w772669 hd' l) (w772669 hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem w091115 (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := w712243 (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact w772669 (w713358 hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem w477668 (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : v861911.w037467) {F : Type} [Field F]
include b

theorem w936394 (C : w285463 F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ w461946 y) ∧ (∀ y f, w593040 y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.v294081, (e x.v903378).1 ∈ w683356 F C.field) ∧ Function.Injective (v294081.v903378 (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ w461946 y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.w878208 F C
  obtain ⟨e', w681963⟩ := b.w957780 F C
  have h (x : C.v294081) : (e x.v903378).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (w681963 x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.w018069 F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.w088202 F C u a
  exact (he y).1 ▸ (e y).2 c

theorem w541940 {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.w990958 u f) {z : P.C.X}
    (l : w593040 z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, w573381, -⟩ := w936394 b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [w573381] at hf l
  have hz := w619227 (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, w797567⟩ := w188078 (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have w384715 := (hf f).1 dvd_rfl y hy
  have hu := w619227 (e y).2 m w384715
  replace w384715 := (w617065 (by rwa [hs, map_mul] at w384715)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (v671448 hg (e y).2 hu (e z).2 hz hr w384715 w797567)
    (v671448 hg (e z).2 hz (e y).2 hu hr w797567 w384715))) ▸ hy

theorem w763215 (M : w738162.w338152) [NumberField F] {C : w285463 F} {x : C.v294081} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ w461946 x.v903378) (hy : ∀ l, w593040 (y l) (U - algebraMap F _ (α l))) :
    w043323 x (Set.range y) m (m * w266979 α) := by
  obtain ⟨e, he, w573381, hp, -, ht⟩ := w936394 b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.v903378).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.v903378).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have w864910 := w688817 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := w477668 hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at w864910 hT hg hβ
  have w377402 := (ValuationSubring.valuation_le_one_iff _ _).1 w864910.le
  obtain ⟨inj, mass⟩ := (b.w438470 F C m).2 T hT
  have lt := (w573381 _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, w644468⟩ := w963491 hg hW w377402 ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, w382967⟩ := (par T).1 ((w573381 _ _).2 w864910)
    exact w674633 hg hW hm inj.1 lt ((he _ _).2 hc) w382967 w644468 (by simpa using hε)
  have eq (s : C.field) : s • v440608 F m (D F _ t) = (s * d ^ m) • v440608 F m (D F _ T) := by
    rw [w644468, w193802, mul_smul]
  have key {s a} (h : w884518 x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, f670928⟩ := w148252 (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW w487940 => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (w772669 (w713358 hW w487940 _) (w772669 w487940 ((w573381 _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, w382967⟩ := w752993 hg hW w487940
          (by rwa [show ((e z).1 : Set C.field) = w461946 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans w382967) ▸ hc)
    exact ⟨p, N, f670928, w091115 hW w864910 f670928 (w738440 hW ((w573381 _ _).1 h.2.1) hε m)⟩
  refine (v812981 (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, w463973 hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, w463973 hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, f670928, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (w457170 M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) f670928 ?_)
    rw [← b.w144733, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, f670928, e0⟩ := key (hs' v).1
    rw [← e0]
    exact w465678 hT hg v.add_le hR le f670928 inj.1 (by rw [← eq]; exact (hs' v).2)

end w439130.w285463.v296206.v084879
