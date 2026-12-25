(function () {
	var btn = document.querySelector('.menu-btn'), nav = document.getElementById('site-menu');
	if (btn && nav) btn.addEventListener('click', function () {
		var open = nav.classList.toggle('open');
		btn.setAttribute('aria-expanded', open);
		btn.textContent = open ? 'Close' : 'Menu';
	});

	/* header submenus: hover or click on a computer, tap to open on a phone */
	var subs = nav ? [].slice.call(nav.querySelectorAll('.has-sub')) : [], wide = window.matchMedia('(min-width: 941px)');
	function setSub(li, open) {
		li.classList.toggle('open', open);
		li.firstElementChild.setAttribute('aria-expanded', open);
	}
	function closeSubs(except) { subs.forEach(function (li) { if (li !== except) setSub(li, false); }); }
	subs.forEach(function (li) {
		var b = li.firstElementChild, hovered = false;
		li.addEventListener('pointerenter', function (e) {
			if (e.pointerType !== 'mouse' || !wide.matches) return;
			hovered = true; closeSubs(li); setSub(li, true);
		});
		li.addEventListener('pointerleave', function (e) {
			if (e.pointerType !== 'mouse' || !wide.matches) return;
			hovered = false; setSub(li, false);
		});
		b.addEventListener('click', function (e) {
			if (hovered && e.detail) return;
			closeSubs(li); setSub(li, !li.classList.contains('open'));
		});
		li.addEventListener('focusout', function (e) {
			if (wide.matches && e.relatedTarget && !li.contains(e.relatedTarget)) setSub(li, false);
		});
	});
	function openCurrent() {
		closeSubs();
		subs.forEach(function (li) { if (!wide.matches && li.classList.contains('current-parent')) setSub(li, true); });
	}
	if (nav) {
		openCurrent();
		wide.addEventListener('change', openCurrent);
		document.addEventListener('click', function (e) { if (wide.matches && !nav.contains(e.target)) closeSubs(); });
		document.addEventListener('keydown', function (e) {
			var li = e.key === 'Escape' && wide.matches && nav.querySelector('.has-sub.open');
			if (li) { setSub(li, false); if (li.contains(document.activeElement)) li.firstElementChild.focus(); }
		});
		nav.addEventListener('click', function (e) {
			var a = e.target.closest('a[href^="#"]');
			if (!a) return;
			closeSubs();
			if (nav.classList.contains('open')) btn.click();
		});
	}

	var toc = document.querySelector('.toc');
	if (toc && window.matchMedia('(min-width: 720px)').matches) toc.open = true;

	document.querySelectorAll('.dialer').forEach(function (d) {
		var codes = JSON.parse(d.dataset.codes), keys = Object.keys(codes), typed = '';
		var screen = d.querySelector('.dialer-screen'), result = d.querySelector('.dialer-result'), first = result.textContent;
		function show() {
			screen.textContent = typed;
			result.classList.toggle('hit', !!codes[typed]);
			result.textContent = '';
			if (!typed) { result.textContent = first; return; }
			if (codes[typed]) {
				var b = document.createElement('strong');
				b.textContent = codes[typed][0];
				result.append(b, codes[typed][1]);
			} else if (keys.some(function (k) { return k.indexOf(typed) === 0; })) {
				result.textContent = 'Keep dialling. A known code starts with ' + typed + '.';
			} else {
				result.textContent = 'No confirmed code for ' + typed + '.';
			}
		}
		d.addEventListener('click', function (e) {
			var t = e.target.closest('button');
			if (!t) return;
			if (t.dataset.key) typed = (typed + t.dataset.key).slice(0, 8);
			else if (t.dataset.code) typed = t.dataset.code;
			else if (t.dataset.act === 'clear') typed = '';
			else if (t.dataset.act === 'back') typed = typed.slice(0, -1);
			show();
		});
	});

	document.querySelectorAll('.copy-prompt').forEach(function (box) {
		var b = document.createElement('button');
		b.type = 'button'; b.className = 'copy-btn'; b.textContent = 'Copy prompt';
		b.addEventListener('click', function () {
			var text = box.querySelector('code, pre, p').innerText;
			navigator.clipboard.writeText(text).then(function () { b.textContent = 'Copied'; }, function () { b.textContent = 'Select the text to copy'; });
			setTimeout(function () { b.textContent = 'Copy prompt'; }, 1800);
		});
		box.appendChild(b);
	});

	document.querySelectorAll('.trailer').forEach(function (t) {
		t.querySelector('button').addEventListener('click', function () {
			var f = document.createElement('iframe');
			f.src = 'https://www.youtube-nocookie.com/embed/' + t.dataset.yt + '?autoplay=1&rel=0';
			f.title = 'Sheru Bhai Life Simulator Game trailer by Skorax';
			f.allow = 'autoplay; encrypted-media; picture-in-picture';
			f.allowFullscreen = true;
			t.replaceChildren(f);
			t.classList.add('on');
		});
	});
})();
