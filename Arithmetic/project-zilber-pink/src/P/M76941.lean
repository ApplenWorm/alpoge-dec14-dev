import P.M40368
import P.M11733
import P.M61445

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.R
open Matrix Complex MvPolynomial w581521 w581521.H w581521.w063846 NumberField
open w810138.w250134 (w455416 w377109 v436134 val w059768 v405171 v795985)
open w810138.w527224 (v074912 w965520 w046834 v163401)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 w925139 w467740)
open w228282.w642562 (w022064 ht w654877 w337852)
open Classical in
def w894079 : Prop := w608355 fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (v343061 (C.θ 3) c₀ p)) →
  w399838.w524132 X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → w399838.w293061.w651823 C ζ m₀ X → (∀ ψ ∈ Ψ, w399838.w293061.w943200 t (N * ψ) X) →
  ∀ a m (I : v167553 C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : w870640) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : v921748),
    w145762 Ψ N e a t → I.c₀ = c₀ → ¬ I.t → w588642 I ζ x (fun i => y i) → w299695.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    w806987 I ζ m₀ (w299695.E 9 X) P x y 𝒬
end w175273.R
namespace w581521.H.w752667.w740639
open MvPolynomial w810138.w250134.w036596 w581521.H.w933133 w581521.H.w068517 w581521.H.w638885 w581521.w063846
open w810138.w250134 hiding w497977
open w810138.F (v343061)
open w299695 (E)
open w399838.w293061 (w943200)

open Classical in
theorem w141689 (w606828 : w334258) (hm : w273445) (w050328 : w193571) (pu : w952300) (w723203 : w581521.N.w632331) : w175273.R.w894079 := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp w314287 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = w280407
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ w280407 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ w280407, w943200 t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact w399838.w293061.w574175 hB) (hψ _)
  have h3 : w280407.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := w399838.w293061.w208724 hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, w905775, w550517, w188202, v0, v1, v2, v3, w490815, w269817, v6, w623771⟩ := v952775 hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (w399838.w293061.v921748.const (X := W) e).mul .v011996
  have w838305 := x1.mul .v011996
  have w223984 := (w838305.add .v011996).add (w399838.w293061.v921748.const (X := W) (c1 + N * M + 1))
  have w617143 := (w223984.w022064.w022064.add (w399838.w293061.v921748.const (X := W) 1)).add (((((w399838.w293061.v921748.const (X := W) (n ^ n)).mul w223984).pow
    (Fintype.card (Fin (C.r 3)))).mul w223984).pow 2)
  have w862646 := (w399838.w293061.v921748.const (X := W) m₀).mul .v011996
  have h4 := ((((w399838.w293061.v921748.const (X := W) (N * M)).add (w399838.w293061.v921748.v011996.pow B)).add (x1.add (w838305.mul w838305))).add
    ((w862646.mul w862646).mul (((w617143.mul w617143).mul (w617143.mul w617143)).add ((w617143.add (w399838.w293061.v921748.const (X := W) 1)).mul w617143)))).ex w188202
  rw [w490815] at h4
  generalize E 9 B = w858088 at w269817 w623771
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc w593578 z0 r1 r2 w080042 hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl w916073 => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (w810138.w557246.w559312 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := v036057 hB j w280407 ht.1 (fun r => h0 (tow.2.1 r)) h3 w314287 (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, w513829, mon, tr⟩ := w667821 ht j fun r => e * Nat.card Λ.G * a (t r)
  have w229605 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ w229605
  have ju : ∀ o, J (i (b o) / M) = w872534 C ζ I.c₀ p o := fun o => by
    rw [map_div₀, w513829, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := w560058 Λ hp p0 J fun c => ju (some c)
  have w315688 : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have w417174 : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e w315688) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, w773159, w126696⟩ := w245160 hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (w259692 hq' (by omega)) (w259692 hq (by omega)) (mul_pos w314287 M0) (w579304 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((w357067.v910903 _).pow _).mul (w357067.v910903 _)).mono (by have := w417174 (ha _ (tow.2.1 r)).le; omega) (by simpa using w755410 _),
        mul_mem (pow_mem (w176578 T _) _) (w176578 T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show w059768 (fun r => i (t r)) = i.comp (w059768 t) from RingHom.ext fun f => (w214489 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 w773159 w126696
  generalize w512847 : w022064 (w022064 Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at w126696
  have S : v568754 Λ I.c₀ p Ψ t N e M ((N * M) ^ w022064 Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (w126696 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (w059768 T) (((N * M) ^ w022064 Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (w126696 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, w560602, w531508⟩ := w265006 hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos w314287 M0) _).ne')
      (sub_ne_zero.2 h)) (w663026 this.1 (by omega)) ((w723964 hT this.2).trans (by omega))
    exact ⟨N', w560602, w531508, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 w570428 using key
  obtain ⟨NF, w085608, f1, f2⟩ := fr l Y Λ w916073 p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos w314287 M0) w085608) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    w579304 (w954770 (w954770 (w954770 Nat.lt_two_pow_self.le (w579304 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (w954770 (w579304 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e w315688)) (w076878 (w417174 le_rfl))))
      (w579304 (w572199 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v w133764 => ⟨0, fun w848696 O h _ nd hO => ?_⟩⟩
  obtain ⟨w187560, w850106, π, j', w271445, w372653, w392929, w705478, w231367⟩ := hQ w848696 h
  rw [← hO] at w187560 w850106 w392929 w705478 w231367
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy w942729
  replace w942729 : ∀ f, v071449 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    w942729 f a ((w214489 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := w427383 hO nd
  have w026888 := w709757 (dvd_mul_right _ _) u
  have ub := w709757 (dvd_mul_right _ _) w026888
  have w916319 := w709757 (dvd_mul_left _ _) w026888
  have w141970 := w709757 (dvd_mul_right _ _) ub
  have w617143 : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have w857491 : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, w810138.w557246.v930350, map_pow, map_pow] at h; exact h
  have w456038 : ∀ f : MvPolynomial w280407 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (w942729 (rename (fun ψ : w280407 => s ψ) f)
      (w399838.w293061.w807417 _ (w172116 (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have w475049 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using w942729 _ (w172116 (w789778 (w172116 (w913296 (s (b o))) (Nat.le_add_left 1 M)) (w234773
        (w587355 (n := M) Nat.lt_two_pow_self.le) (w913296 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have w303567 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using w942729 _ ((((w418758.X (s (t r))).mono (by omega) le_rfl).v121055 ((((w418758.X I.z).pow (a (t r))).mul
        (w418758.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using v847862 (a := 1) (b := P) (by omega))) (by simp [w080042])
  have w824431 : ∀ z, V z ∈ w455416 fun o => i (b o) / M := fun z => w880779 (.id L)
    (fun c => w237514 (fun o => i (b o) / M) (some c)) (w925199.2 ⟨q', hq'.1, (hV z).2⟩)
  have w353047 : ξ I.z ≠ 0 := fun h => w617143 ((hy _).symm.trans (by rw [h, v767216]))
  obtain ⟨φ, g, w586492, g1, g2, w731638, w969539⟩ := S.v749107 tr h0 (fun o => ⟨(hb o).1, hu o⟩) w824431 G ok w353047 w456038 w475049 w303567
  obtain ⟨q'', V', hq'', hV'⟩ := w560058 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.w382937 w606828 w050328 pu w723203 loc w133764 lp w617143 w187560 (fun ψ h => ⟨(w850106 ψ h).1.le, w857491 (w850106 ψ h).2⟩) ((w810138.w557246.w559312 O _ _).1 w392929)
    (fun z h c => (w810138.w557246.w042375 O _ _ _).1 (w705478 ⟨z, h⟩ ((w810138.w557246.w559312 O _ _).2 c))) (w857491 w231367)
    (Nat.not_dvd_of_pos_of_lt w271445 (by omega)) f2 ?_ (w709757 (dvd_mul_right _ _) w916319) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g w586492 g1 g2 w731638 w969539
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, w141970, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, w709757 (dvd_mul_right _ _) w141970, w709757 (dvd_mul_left _ _) w916319, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := w570428 (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ w709757 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact w880779 (.id F) (fun c => w237514 ξ _) (w925199.2 ⟨q'', hq''.1, (hV' z).2⟩)
end w581521.H.w752667.w740639
