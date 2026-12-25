# Sheru Bhai Guide

Plain HTML site for sherubhai.com.in. There is no build step and no database: edit a file, push, and upload or deploy the folder as it is.

- `index.html` is the home page. Every other page is `<page>/index.html`.
- `assets/css/` has the styles. Colours for the dark theme are in `dark.css`.
- `assets/images/` has the pictures, `assets/game/` has the Sheru City Drive browser game.
- `sitemap.xml` and `robots.txt` use https://sherubhai.com.in.
- The header and footer are repeated in every page, so change them in all files.

To preview it, run this in the folder and open http://localhost:8080

    python3 -m http.server 8080
