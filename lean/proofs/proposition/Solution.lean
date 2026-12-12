import Target

private theorem DigitArcs.cycle (b n : ℕ) (hn : 0 < n) :
    ∃ j k : ℕ, j < k ∧ k ≤ n ∧ b ^ j ≡ b ^ k [MOD n] := by
  let residue : Fin (n + 1) → Fin n := fun i =>
    ⟨b ^ i.val % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  have hval := congrArg Fin.val heq
  change b ^ i.val ≡ b ^ j.val [MOD n] at hval
  have hij : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i.val, j.val, h, by omega, hval⟩
  · exact ⟨j.val, i.val, h, by omega, hval.symm⟩

private theorem DigitArcs.advance {b n j k : ℕ} (hjk : j ≤ k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) {e : ℕ} (he : j ≤ e) :
    b ^ e ≡ b ^ (e + (k - j)) [MOD n] := by
  have he₁ : j + (e - j) = e := by omega
  have he₂ : k + (e - j) = e + (k - j) := by omega
  simpa only [← pow_add, he₁, he₂] using hmod.mul_right (b ^ (e - j))

private theorem DigitArcs.reduce {b n j k : ℕ} (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (e : ℕ) :
    ∃ i : Fin n, b ^ e ≡ b ^ i.val [MOD n] := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h : e < n
    · exact ⟨⟨e, h⟩, Nat.ModEq.refl _⟩
    · let earlier := e - (k - j)
      have hs : earlier + (k - j) = e := by dsimp [earlier]; omega
      obtain ⟨i, hi⟩ := ih earlier (by dsimp [earlier]; omega)
      have hstep := DigitArcs.advance hjk.le hmod (e := earlier) (by dsimp [earlier]; omega)
      rw [hs] at hstep
      exact ⟨i, hstep.symm.trans hi⟩

private theorem DigitArcs.delay {b n j k e : ℕ} (hjk : j < k)
    (hmod : b ^ j ≡ b ^ k [MOD n]) (he : j ≤ e) (t : ℕ) :
    b ^ e ≡ b ^ (e + t * (k - j)) [MOD n] := by
  induction t with
  | zero => simpa using Nat.ModEq.refl (b ^ e)
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (DigitArcs.advance hjk.le hmod (by omega))

private theorem DigitArcs.sum_concat {b : ℕ} (hb : 1 < b) (r U V : ℕ)
    (hU : 0 < U) (hV : V < b ^ r) :
    (Nat.digits b (b ^ r * U + V)).sum = (Nat.digits b U).sum + (Nat.digits b V).sum := by
  have hlen := (Nat.digits_length_le_iff hb V).mpr hV
  have h := congrArg List.sum (Nat.digits_append_zeroes_append_digits
    (b := b) (n := V) (m := U) (k := r - (Nat.digits b V).length) hb hU)
  rw [Nat.add_sub_of_le hlen] at h
  simpa [List.sum_append, List.sum_replicate, add_comm] using h.symm

private theorem DigitArcs.expand (b : ℕ) (digits : List ℕ) :
    ∃ exps : List ℕ, exps.length = digits.sum ∧
      (exps.map (b ^ ·)).sum = Nat.ofDigits b digits := by
  induction digits with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a digits ih =>
    obtain ⟨exp, hlen, hsum⟩ := ih
    refine ⟨List.replicate a 0 ++ exp.map Nat.succ, by simp [hlen], ?_⟩
    simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, mul_one, List.map_map, Nat.ofDigits_cons]
    have hscaled (l : List ℕ) :
        (l.map (fun x => b ^ x.succ)).sum = b * (l.map (b ^ ·)).sum := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
        rw [pow_succ']
    change a + (exp.map (fun x => b ^ x.succ)).sum = _
    rw [hscaled, hsum]

private theorem DigitArcs.sum_mod {n : ℕ} {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x, f x ≡ g x [MOD n]) : (l.map f).sum ≡ (l.map g).sum [MOD n] := by
  induction l with
  | nil => exact Nat.ModEq.refl 0
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons] using (h a).add ih

private theorem DigitArcs.realize {b n j k : ℕ} (hb : 1 < b) (hjk : j < k)
    (hk : k ≤ n) (hmod : b ^ j ≡ b ^ k [MOD n]) (exps : List ℕ) :
    ∃ W : ℕ, (Nat.digits b W).sum = exps.length ∧
      W ≡ b ^ n * (exps.map (b ^ ·)).sum [MOD n] := by
  induction exps with
  | nil => exact ⟨0, by simp, by simpa using Nat.ModEq.refl (n := n) 0⟩
  | cons e exps ih =>
    obtain ⟨W, hWdigits, hW⟩ := ih
    let len := (Nat.digits b W).length
    let p := k - j
    let shift := n + e + len * p
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hlarge : len ≤ shift := by
      have hmul := Nat.mul_le_mul_left len hp
      simp only [Nat.mul_one] at hmul
      dsimp only [shift]
      omega
    have hfit := (Nat.digits_length_le_iff hb W).mp hlarge
    have hperiod := DigitArcs.delay hjk hmod (e := n + e) (by omega) len
    have hterm : b ^ shift ≡ b ^ n * b ^ e [MOD n] := by
      simpa only [shift, p, pow_add b n e] using hperiod.symm
    refine ⟨b ^ shift + W, ?_, ?_⟩
    · have hconcat := DigitArcs.sum_concat hb shift 1 W (by decide) hfit
      simpa [Nat.digits_of_lt b 1 (by decide) hb,
        hWdigits, Nat.add_comm] using hconcat
    · simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using hterm.add hW

theorem wishpool_solution : wishpool_target_prop := by
  intro b n hb hn
  dsimp only
  let d := Nat.gcd (b - 1) n
  let out : Set ℕ :=
    {u | 0 < u ∧ ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ (Nat.digits b N).sum = u}
  change (out = {u : ℕ | 0 < u ∧ d ∣ u}) ↔
    ∃ exponents : Fin d → Fin n, n ∣ ∑ i, b ^ (exponents i).val
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  obtain ⟨j, k, hjk, hk, hcycle⟩ := DigitArcs.cycle b n (by omega)
  constructor
  · intro hall
    have hmem : d ∈ out := hall.symm ▸ (show d ∈ {u : ℕ | 0 < u ∧ d ∣ u} from
      ⟨hd, dvd_refl _⟩)
    obtain ⟨_, N, _, hN, hsum⟩ := hmem
    obtain ⟨exps, hlen, hexps⟩ := DigitArcs.expand b (Nat.digits b N)
    rw [hsum] at hlen
    rw [Nat.ofDigits_digits] at hexps
    choose residue hresidue using DigitArcs.reduce hjk hk hcycle
    have hmod := DigitArcs.sum_mod exps (b ^ ·) (fun e => b ^ (residue e).val) hresidue
    have hdiv : n ∣ (exps.map (fun e => b ^ (residue e).val)).sum :=
      (hmod.dvd_iff (dvd_refl n)).mp (hexps ▸ hN)
    refine ⟨fun i => residue (exps.get (i.cast hlen.symm)), ?_⟩
    rw [← List.sum_ofFn]
    convert hdiv using 2
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp
  · rintro ⟨exponents, hdiv⟩
    let l := List.ofFn fun i : Fin d => (exponents i).val
    obtain ⟨W, hWdigits, hW⟩ := DigitArcs.realize (by omega) hjk hk hcycle l
    have hldiv : n ∣ (l.map (b ^ ·)).sum := by simpa [l, List.sum_ofFn] using hdiv
    have hWdiv : n ∣ W :=
      (hW.dvd_iff (dvd_refl n)).mpr (dvd_mul_of_dvd_right hldiv _)
    have hWsum : (Nat.digits b W).sum = d := by simpa [l] using hWdigits
    have hWpos : 0 < W := by
      by_contra! h
      obtain rfl : W = 0 := by omega
      simp at hWsum
      omega
    ext u
    change (0 < u ∧ ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ (Nat.digits b N).sum = u) ↔
      (0 < u ∧ d ∣ u)
    constructor
    · rintro ⟨hu, N, _, hN, rfl⟩
      refine ⟨hu, ?_⟩
      have hmod := Nat.ofDigits_modEq' b 1 (b - 1)
        (Nat.modEq_sub (by omega : 1 ≤ b)) (Nat.digits b N)
      rw [Nat.ofDigits_digits, Nat.ofDigits_one] at hmod
      exact (hmod.dvd_iff (Nat.gcd_dvd_left _ _)).mp ((Nat.gcd_dvd_right _ _).trans hN)
    · rintro ⟨hu, t, rfl⟩
      have hwitness (s : ℕ) : ∃ N : ℕ, n ∣ N ∧ (Nat.digits b N).sum = d * s := by
        induction s with
        | zero => exact ⟨0, dvd_zero _, by simp⟩
        | succ s ih =>
          obtain ⟨N, hN, hNs⟩ := ih
          let len := (Nat.digits b N).length
          have hfit : N < b ^ len := (Nat.digits_length_le_iff (by omega) N).mp le_rfl
          exact ⟨b ^ len * W + N, dvd_add (dvd_mul_of_dvd_right hWdiv _) hN, by
            rw [DigitArcs.sum_concat (by omega) len W N hWpos hfit, hWsum, hNs,
              Nat.mul_succ, Nat.add_comm]⟩
      obtain ⟨N, hN, hNsum⟩ := hwitness t
      refine ⟨hu, N, ?_, hN, hNsum⟩
      have hbound := Nat.sum_le_ofDigits (Nat.digits b N) (by omega : 1 ≤ b)
      rw [Nat.ofDigits_digits, hNsum] at hbound
      exact lt_of_lt_of_le hu hbound
