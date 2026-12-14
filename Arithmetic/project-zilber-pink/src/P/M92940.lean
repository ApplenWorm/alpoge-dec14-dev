module
public import P.M69161
public import P.M50123
public import P.M86804
public import P.M02932
public import P.M00266
public import P.M02695
public import P.M38715
public import P.M65676
public import P.M69789
public import P.M51352

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w906738
open w357961 w883580.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)

theorem w371876 {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ v675756 ω (a • (1 : Matrix κ κ O)) k i - v675756 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [v675756, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem w747861 {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    w711097 T ω (0 : O) S = ⊥ := by
  have e : v675756 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [v675756]
  simp only [w711097, w796711, e, v747052.Sub.w679744]

theorem w089422 {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    w711097 T ω a (w711097 T ω b S) = w711097 T ω (a * b) S := by
  classical
  have e : v675756 ω (a • (1 : Matrix κ κ O)) * v675756 ω (b • (1 : Matrix κ κ O)) =
      v675756 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← w919850, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [w711097, w796711, v747052.Sub.v708928, e]

theorem w481668 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem w022597 {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.v001542 P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (w573381 : w581611 T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    w711097 T ω a (v κ) ≤ T.w857491 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ w711097 T ω (η N) (T.o.pow (κ × D)) ⊔ T.w857491 N (T.o.pow (κ × D)) := by
    rw [← ((w573381 κ).2 N)]; exact le_sup_left
  refine (v747052.Sub.v146988 _ h1).trans ?_
  rw [v747052.Sub.v732127]
  change w711097 T ω a (w711097 T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [w089422]
  refine sup_le ?_ (w766543.w889283 (T := T) (N : ℝ) (v675756 ω (a • (1 : Matrix κ κ O))))
  have h2 := w645948.w287448 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := v675756 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := v675756 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => w371876 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [w481668] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := w747861 T ω (T.o.pow (κ × D))
  simp only [w711097, w796711] at h3
  rw [h3]
  exact bot_le

theorem w910642 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.v001542 P) {ε : ℕ → O}
    (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u)
    (hu' : w581611 T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : w937777 T ω B)
    (w020163 : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (v675756 ω (ε 1 • t))) (T.w857491 1 (T.o.pow (κ' × D))) =
      T.rel (w796711 T ω t (B ⊓ u κ)) (T.w857491 1 (u κ')) := by
  classical
  have hε' : w265047 (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have w713276 : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using w316566 1
  have w366117 : ε 1 ∉ 𝔓 := fun hm => w713276 (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have w367768 : ε 1 ≠ 0 := fun h0 => w366117 (h0 ▸ 𝔓.zero_mem)
  have w961853 : val (ε 1) = 0 := by
    by_contra w573381
    exact w366117 (by simpa using (w107972 _ w367768 1).2 (Nat.one_le_iff_ne_zero.2 w573381))
  have w974735 := w918381 T ω hT hε hu (κ := κ)
  have hvp := w918381 T ω hT hε hu (κ := κ')
  have hcompl := w221970 T ω hT hε hu hu' (κ := κ')
  have w955620 : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB w974735.1.1
  have hs : w711097 T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [w433587 T ω hT hε 𝔓 val w107972 hP w316566 hε0 hu (B ⊓ u κ) w955620 (w853742 hBs w974735.2) 0
      (by rw [neg_zero, v556251.w033000 w974735.1.1]; exact inf_le_right) (ε 1) w367768, w961853, Nat.cast_zero,
      v556251.w033000 w955620]
  have hX1 : (B ⊓ u κ).map (v675756 ω (ε 1 • t)) = w796711 T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, w919850, ← v747052.Sub.v708928]
    change w796711 T ω t (w711097 T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have w346781 : w796711 T ω t (B ⊓ u κ) ≤ u κ' :=
    (v747052.Sub.v146988 _ inf_le_right).trans (w458782 T ω hT hε hu t)
  have w840839 : (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ≤ u' κ' :=
    (v747052.Sub.v146988 _ inf_le_right).trans (w458782 T ω hT hε' hu' (ε 1 • t))
  have w219705 : (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ≤ T.w857491 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, w919850, ← v747052.Sub.v708928]
    refine (v747052.Sub.v146988 _ ((v747052.Sub.v146988 _ inf_le_right).trans
      (w458782 T ω hT hε' hu' t))).trans ?_
    have w728137 : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := w022597 T ω (κ := κ') hT hu' (ε 1) 1 w728137
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (v675756 ω (ε 1 • t)) = w796711 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) := by
    conv_lhs => rw [w021222 T ω hT hε hu hu' B hB hBs w020163]
    rw [v747052.Sub.v732127, hX1]
  have w080721 : B.map (v675756 ω (ε 1 • t)) ∈ T.C (κ' × D) := T.w944867 _ B hB
  have hXs : w937777 T ω (B.map (v675756 ω (ε 1 • t))) := w118337 (ε 1 • t) hBs
  have w911548 : B.map (v675756 ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (v747052.Sub.v146988 _ w020163).trans (w242189 _)
  have w224487 : T.w857491 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.w647272 1 _ v556251.w909028
  have hPs : w937777 T ω (T.w857491 1 (T.o.pow (κ' × D))) := fun a =>
    w766543.w889283 (T := T) 1 _
  have w430147 : T.w857491 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.w181628 1 zero_le_one _ v556251.w909028
  have hm1 : (w796711 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (v675756 ω (ε 1 • t))) ⊓ u κ' = w796711 T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ w346781]
    have e : (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans w840839)
    rw [e, sup_bot_eq]
  have w304552 : (w796711 T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (v675756 ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ w840839]
    have e : w796711 T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans w346781) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.w857491 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.w857491 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have w579418 : T.rel ((B ⊓ u' κ).map (v675756 ω (ε 1 • t))) (T.w857491 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ≤ T.w857491 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf w219705 w840839
    rw [w289466.v518576 _ (show (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ⊓ (T.w857491 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (v675756 ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      w289466.w616425]
  rw [w044494 T ω hT hε hu hu' _ _ w080721 hXs w911548 w224487 hPs w430147, hX, hm1, w304552, hp1, w579418, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : v921748 L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (w963359 : w005550 (h.A.pl p.1.P).T h.ω p.1.P p.1.v113605 u f)

theorem w151662 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.v857391 ((h.A.w199037 p.1.P (h.e κ S)).map (v675756 h.ω (ε 1 • t))) =
      (f : ℝ) * w963359.T'.v857391 (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) := by
  classical
  haveI : p.1.v113605.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.v001542 p.1.P := h.w483140 p.1.P
  have w513829 := Ext.w661759 h p w963359 ε hε w316566 hε0 hu hu' hcard S
  have w790301 := (h.A.w087250 p.1.P (h.e κ S)).1
  have hBs := h.w590016 p.1.P S
  have w596486 : (f : ℝ) * w963359.T'.v857391 (w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t)) =
      ((h.A.pl p.1.P).T.rel (w796711 (h.A.pl p.1.P).T h.ω t (h.A.w199037 p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.w857491 1 (u κ'))).toReal := by
    rw [v556251.v857391, ← w513829, ← w963359.w330436, ← w963359.w036267 κ', ← w963359.w751805 1 (w963359.T'.o.pow κ') v556251.w909028, w963359.w549798,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [w596486, v556251.v857391]
  congr 1
  exact w910642 (h.A.pl p.1.P).T h.ω hT hε p.1.v113605 w963359.val w963359.w086193 w963359.w873817 w316566 hε0 hu hu' t _
    w790301.1 hBs w790301.2.1

end w883580.Field.w906738
